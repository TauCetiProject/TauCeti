/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Isogeny.Groupoid
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.Hom
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedImmersion

/-!
# Opers of a semisimple group through its adjoint group

Let `G → G'` be an isogeny of split semisimple groups over a field `k` of characteristic zero, with
`G'` adjoint, and let `T → T'` be the induced homomorphism of split maximal tori. All opers in this
file are connections over a differential algebra `B` on the trivial torsor with its **constant Borel
reduction**. For `G'` they have no automorphisms, and their isomorphism classes are the tuples of
Drinfeld–Sokolov coordinates (`TauCeti.Algebra.AlgebraicGroup.Oper.Groupoid`). This file describes
the opers of `G` in the same terms.

* The automorphism group of an oper of `G` is the group of `B`-points of the kernel of `T → T'`,
  which is the centre of `G`. These automorphisms are horizontal.
* The isomorphism classes of opers of `G` are the pairs of a tuple of Drinfeld–Sokolov coordinates
  and a coset of the image of `T(B) → T'(B)`.

For `SL₂ → PGL₂` the map `T(B) → T'(B)` is the squaring map of `Bˣ`. So an oper of `SL₂` has
automorphism group `μ₂(B)`, and the opers of `SL₂` with the constant Borel reduction and a given
image in `PGL₂` are classified by the units of `B` modulo squares. Opers whose Borel reduction is
not isomorphic to the constant one are not covered, even if the underlying `SL₂`-torsor is trivial:
a nontrivial line bundle whose square is trivial can give such opers with the same image in `PGL₂`.

The hypotheses are stated for a based homomorphism (`BialgHom.IsBasedHom`) such that the roots of
`G'` span the characters of `T'` and the sum of the chosen negative simple root vectors of `G'`
belongs to an `sl₂` triple with neutral element `2ρ^∨`. The groups themselves need not be reductive.

## Main definitions

* `IsSl2Triple.operAutEquiv`: the automorphism group of an oper of `G`.
* `IsSl2Triple.operClassEquivProdQuotient`: the isomorphism classes of opers of `G` with the
  constant Borel reduction.

## Main results

* `BialgHom.IsBasedHom.bijOn_mapDomain_unipotent`: for groups of finite type over a field of
  characteristic zero `N(B) → N'(B)` is bijective.
* `IsSl2Triple.comp_gauge_operGroupoid_hom_eq_zero`: the automorphisms of an oper are horizontal.
* `IsSl2Triple.operClassEquivProdQuotient_mk` and `IsSl2Triple.fst_operClassEquivProdQuotient_mk`:
  the two invariants of an oper.

## References

* A. Beilinson, V. Drinfeld, *Opers*, [arXiv:math/0501398](https://arxiv.org/abs/math/0501398),
  §1.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.
-/

public section

open CategoryTheory TauCeti RootPairing WithConv LieAlgebra Derivation Derivation.OperGroupoid

universe u v v' w w' x

variable {k H H' M M' : Type u} {ι : Type v} {ι' : Type v'} {N : Type w} {N' : Type w'}
  [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Finite ι] [Finite ι']
  {P : RootDatum ι M N} {P' : RootDatum ι' M' N'} {φ : H' →ₐc[k] H}
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  {π' : H' →ₐc[k] MonoidAlgebra k (Multiplicative M')} {b : P.Base} {b' : P'.Base} {f : P'.Hom P}
  {B : Type*} [CommRing B] [Algebra k B]

/-- **The unipotent radicals of the Borel subgroups do not change along a based homomorphism** of
groups of finite type over a field of characteristic zero: `N(B) → N'(B)` is bijective. -/
theorem BialgHom.IsBasedHom.bijOn_mapDomain_unipotent [Algebra.FiniteType k H]
    (h : φ.IsBasedHom π π' b b' f) :
    Set.BijOn (BialgHom.mapDomain (A := B) φ)
      (Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)))
      (Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b'))) :=
  h.cocharacter_comp ▸ BialgHom.bijOn_mapDomain_unipotent h.bijective_dualCotangentMap _ B

namespace IsSl2Triple

variable {e' : ∀ i : b'.support,
    k ≃ₗ[k] adjointWeightSpace π' (Multiplicative.ofAdd (-(P'.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H')}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H')).symm
      (derivationComp (B := k) (π'.cocharacter (P'.twoWeylCocharacter b'))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e' i 1 : Module.Dual k (Bialgebra.CotangentSpace k H'))))
  (hspan : P'.rootSpan ℤ = ⊤) (D : Derivation k B B)
  (h : φ.IsBasedHom π π' b b' f)

include hspan in
omit [CharZero k] [Algebra.FiniteType k H'] [Finite ι'] in
/-- The torus of the adjoint group is a closed subgroup. -/
private theorem surjective_of_negSimpleFrame [Module.Finite k (Bialgebra.CotangentSpace k H')]
    (e' : ∀ i : b'.support,
      k ≃ₗ[k] adjointWeightSpace π' (Multiplicative.ofAdd (-(P'.root i)))) :
    Function.Surjective π' :=
  BialgHom.surjective_of_rootSpan_eq_top
    (fun i hi ↦ Submodule.nontrivial_iff_ne_bot.mp (e' ⟨i, hi⟩).symm.toEquiv.nontrivial) hspan

section Aut

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {e : ∀ i : b.support,
    k ≃ₗ[k] adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}

include t hspan in
/-- If the target group is adjoint, the lifts of an oper form a full subcategory of the opers of
`G`. -/
theorem full_proj_operGroupoid_mapDomain (c : D.OperGroupoid e') :
    (CostructuredArrow.proj (mapDomain e e' D h) c).Full where
  map_surjective {a _} g :=
    have := t.subsingleton_operGroupoid_hom hspan D ((mapDomain e e' D h).obj a.left) c
    ⟨CostructuredArrow.homMk g (Subsingleton.elim _ _), rfl⟩

/-- **The automorphism group of an oper** of a semisimple group `G` in characteristic zero, on the
trivial torsor with its constant Borel reduction, is the group of `B`-points of the kernel of
`T → T'`, where `G → G'` is an isogeny onto the adjoint group. By
`RootPairing.Hom.mem_ker_pointsMap_weightMap_iff` this kernel is the intersection of the kernels of
the roots, which is the centre of `G`. An automorphism corresponds to its gauge transformation. -/
noncomputable def operAutEquiv (hπ : Function.Surjective π) (a : D.OperGroupoid e) :
    Aut a ≃* (DiagonalizableGroup.pointsMap (R := k) (A := B)
      f.weightMap.toAddMonoidHom.toMultiplicative).ker :=
  have := t.full_proj_operGroupoid_mapDomain (e := e) hspan D h ((mapDomain e e' D h).obj a)
  ((Functor.FullyFaithful.ofFullyFaithful (CostructuredArrow.proj (mapDomain e e' D h)
    ((mapDomain e e' D h).obj a))).autMulEquivOfFullyFaithful (.mk (𝟙 _))).symm.trans
    (autMapDomainFiberEquiv hπ (surjective_of_negSimpleFrame hspan e') _)

/-- The automorphism of an oper given by a point `s` of the kernel of `T → T'` has gauge
transformation `s`. -/
@[simp]
theorem gauge_operAutEquiv_symm (hπ : Function.Surjective π) (a : D.OperGroupoid e)
    (s : (DiagonalizableGroup.pointsMap (R := k) (A := B)
      f.weightMap.toAddMonoidHom.toMultiplicative).ker) :
    gauge ((t.operAutEquiv hspan D h hπ a).symm s).asIso.hom = BialgHom.mapDomain π s.val := by
  refine Eq.trans ?_ (autGauge_autMapDomainFiberEquiv_symm (h := h)
    (a := .mk (𝟙 ((mapDomain e e' D h).obj a))) hπ (surjective_of_negSimpleFrame hspan e') s)
  rw [autGauge_apply, operAutEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
  -- The projection sends the lift `(a, 𝟙)` to `a`, and an arrow to its `left` part, by definition.
  exact congrArg gauge (Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom _ _ _)

/-- The gauge transformation of an automorphism of an oper is the corresponding point of the
kernel of `T → T'`. -/
-- Match `mapDomain π _` before `BialgHom.mapDomain_apply` unfolds it to a composition.
@[simp↓]
theorem mapDomain_operAutEquiv (hπ : Function.Surjective π) (a : D.OperGroupoid e) (x : Aut a) :
    BialgHom.mapDomain π (t.operAutEquiv hspan D h hπ a x).val = gauge x.asIso.hom := by
  rw [← t.gauge_operAutEquiv_symm hspan D h hπ, MulEquiv.symm_apply_apply]

include t hspan h in
/-- **The automorphisms of an oper are horizontal**: the gauge transformation of an automorphism is
annihilated by the derivation `D`. -/
theorem comp_gauge_operGroupoid_hom_eq_zero {a : D.OperGroupoid e} (g : a ⟶ a) :
    (D : B →ₗ[k] B) ∘ₗ (gauge g).ofConv.toLinearMap = 0 := by
  have := t.subsingleton_operGroupoid_hom hspan D
  exact comp_gauge_left_eq_zero (a := .mk (𝟙 ((mapDomain e e' D h).obj a)))
    (CostructuredArrow.homMk g (Subsingleton.elim _ _))

end Aut

section IsoClass

variable [Algebra.FiniteType k H]
  {e : ∀ i : b.support,
    k ≃ₗ[k] adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {κ : Type*} [Fintype κ]
  (p : Module.Basis κ k (ad k (Module.Dual k (Bialgebra.CotangentSpace k H')) e₀).ker)

/-- The class of the oper of `G` underlying a class of lifts of `∑ᵢ f'ᵢ + ∑ⱼ qⱼ pⱼ`. -/
private noncomputable def operClassOfLiftClass (y : Σ q : κ → B, Quotient (isIsomorphicSetoid
    (CostructuredArrow (mapDomain e e' D h) ((t.operOfCoordsFunctor D p).obj ⟨q⟩)))) :
    Quotient (isIsomorphicSetoid (D.OperGroupoid e)) :=
  Quotient.map (sa := isIsomorphicSetoid _) (sb := isIsomorphicSetoid _) CostructuredArrow.left
    (fun _ _ ⟨i⟩ ↦ ⟨(CostructuredArrow.proj _ _).mapIso i⟩) y.2

/-- The class of opers underlying the class of a lift is the class of the underlying oper. -/
private theorem operClassOfLiftClass_mk (q : κ → B)
    (a : CostructuredArrow (mapDomain e e' D h) ((t.operOfCoordsFunctor D p).obj ⟨q⟩)) :
    t.operClassOfLiftClass D h p ⟨q, Quotient.mk _ a⟩ = Quotient.mk _ a.left :=
  Quotient.map_mk _ _ _

include hspan in
/-- Every class of opers of `G` underlies exactly one class of lifts. -/
private theorem operClassOfLiftClass_bijective :
    Function.Bijective (t.operClassOfLiftClass (e := e) D h p) := by
  constructor
  · rintro ⟨q, x⟩ ⟨q', x'⟩ hxy
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨a', rfl⟩ := Quotient.exists_rep x'
    rw [operClassOfLiftClass_mk, operClassOfLiftClass_mk] at hxy
    obtain ⟨i⟩ := Quotient.exact hxy
    obtain rfl : q = q' :=
      ((t.isIsomorphic_operOfCoordsFunctor_obj_iff hspan D p).mp
        ⟨(asIso a.hom).symm ≪≫ (mapDomain e e' D h).mapIso i⟩).trans
      ((t.isIsomorphic_operOfCoordsFunctor_obj_iff hspan D p).mp ⟨(asIso a'.hom).symm⟩).symm
    have := t.full_proj_operGroupoid_mapDomain (e := e) hspan D h
      ((t.operOfCoordsFunctor D p).obj ⟨q⟩)
    rw [Quotient.sound (⟨(CostructuredArrow.proj _ _).preimageIso i⟩ : IsIsomorphic a a')]
  · intro x
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, ⟨i⟩⟩ : ∃ q, IsIsomorphic ((t.operOfCoordsFunctor D p).obj ⟨q⟩)
        ((mapDomain e e' D h).obj a) :=
      ⟨_, (t.isIsomorphic_operOfCoordsFunctor_obj_iff hspan D p).mpr rfl⟩
    exact ⟨⟨q, Quotient.mk _ (.mk i.inv)⟩, t.operClassOfLiftClass_mk D h p q _⟩

/-- **The isomorphism classes of opers of a semisimple group** `G` in characteristic zero, on the
trivial torsor with its constant Borel reduction, where `G → G'` is an isogeny onto the adjoint
group. Opers on the trivial torsor with another Borel reduction are not classified here. A class is
given by the Drinfeld–Sokolov coordinates `q` of the image in `G'` and by a coset `t` of the image
of `T(B) → T'(B)`: the corresponding opers are those whose image in `G'` is carried to
`∑ᵢ f'ᵢ + ∑ⱼ qⱼ pⱼ` by an element of `t N'(B)`. -/
noncomputable def operClassEquivProdQuotient :
    Quotient (isIsomorphicSetoid (D.OperGroupoid e)) ≃
      (κ → B) × WithConv (MonoidAlgebra k (Multiplicative M') →ₐ[k] B) ⧸
        (DiagonalizableGroup.pointsMap (R := k) (A := B)
          f.weightMap.toAddMonoidHom.toMultiplicative).range :=
  ((Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight fun q ↦
    (isoClassesMapDomainFiberEquiv (c := (t.operOfCoordsFunctor D p).obj ⟨q⟩)
      (surjective_of_negSimpleFrame hspan e') h.bijOn_mapDomain_unipotent.surjOn).symm).trans
    (Equiv.ofBijective _ (t.operClassOfLiftClass_bijective hspan D h p)))).symm

/-- The class of opers with invariants `q` and `s` is that of the lift attached to `s` of the oper
`∑ᵢ f'ᵢ + ∑ⱼ qⱼ pⱼ`. -/
@[simp]
theorem operClassEquivProdQuotient_symm_mk (q : κ → B)
    (s : WithConv (MonoidAlgebra k (Multiplicative M') →ₐ[k] B)) :
    (t.operClassEquivProdQuotient (e := e) hspan D h p).symm (q, QuotientGroup.mk s) =
      Quotient.mk _ (torusLift e h ((t.operOfCoordsFunctor D p).obj ⟨q⟩) s).left := by
  rw [operClassEquivProdQuotient, Equiv.symm_symm, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sigmaEquivProd_symm_apply, Equiv.sigmaCongrRight_apply, Equiv.ofBijective_apply]
  dsimp only
  rw [isoClassesMapDomainFiberEquiv_symm_mk, operClassOfLiftClass_mk]

/-- **The invariants of an oper of `G`.** If `s u`, for a point `s` of `T'` and a point `u` of `N'`,
carries the image of the oper `A` in `G'` to `∑ᵢ f'ᵢ + ∑ⱼ qⱼ pⱼ`, then the invariants of `A` are
`q` and the coset of `s`. -/
theorem operClassEquivProdQuotient_mk
    (A : {A : Derivation k H (Bialgebra.CounitAlgebra k H B) // IsOper e A}) {q : κ → B}
    {s : WithConv (MonoidAlgebra k (Multiplicative M') →ₐ[k] B)} {u : WithConv (H' →ₐ[k] B)}
    (hu : u ∈ Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b')))
    (hA : D.pointGauge (BialgHom.mapDomain π' s * u) (derivationComp (B := B) φ A) =
      operOfCoords e' (fun j ↦ (p j : Module.Dual k (Bialgebra.CotangentSpace k H'))) q) :
    t.operClassEquivProdQuotient hspan D h p (Quotient.mk _ (objEquiv D e A)) =
      (q, QuotientGroup.mk s) := by
  rw [← Equiv.eq_symm_apply, operClassEquivProdQuotient_symm_mk]
  let a : CostructuredArrow (mapDomain e e' D h) ((t.operOfCoordsFunctor D p).obj ⟨q⟩) :=
    mapDomainFiberMk A (BialgHom.mapDomain π' s * u) (BialgHom.mem_operGaugeGroup_iff.mpr
      ⟨s, u, hu, rfl⟩) (by rw [hA, operOfCoordsFunctor_obj, Equiv.symm_apply_apply])
  obtain ⟨i⟩ := (isIsomorphic_mapDomainFiber_iff_of_gauge_eq (a := a)
    (a' := torusLift e h ((t.operOfCoordsFunctor D p).obj ⟨q⟩) s)
    (surjective_of_negSimpleFrame hspan e') h.bijOn_mapDomain_unipotent.surjOn hu (one_mem _)
    (gauge_mapDomainFiberMk_hom _ _ _ _) (by rw [gauge_torusLift_hom, mul_one])).mpr rfl
  have ha : a.left = objEquiv D e A := mapDomainFiberMk_left _ _ _ _
  rw [← ha]
  exact Quotient.sound ⟨(CostructuredArrow.proj _ _).mapIso i⟩

/-- The first invariant of an oper of `G` is the tuple of Drinfeld–Sokolov coordinates of its image
in `G'`. -/
@[simp]
theorem fst_operClassEquivProdQuotient_mk (a : D.OperGroupoid e) :
    (t.operClassEquivProdQuotient hspan D h p (Quotient.mk _ a)).1 =
      t.operClassEquiv hspan D p (Quotient.mk _ ((mapDomain e e' D h).obj a)) := by
  obtain ⟨⟨q, x⟩, ha⟩ :=
    (t.operClassEquivProdQuotient (e := e) hspan D h p).symm.surjective (Quotient.mk _ a)
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← ha, Equiv.apply_symm_apply, ← Equiv.symm_apply_eq, operClassEquiv_symm_apply,
    ← operOfCoordsFunctor_obj t D p ⟨q⟩]
  rw [operClassEquivProdQuotient_symm_mk] at ha
  obtain ⟨i⟩ := Quotient.exact ha
  exact Quotient.sound ⟨(asIso (torusLift e h ((t.operOfCoordsFunctor D p).obj ⟨q⟩) s).hom).symm ≪≫
    (mapDomain e e' D h).mapIso i⟩

end IsoClass

end IsSl2Triple
