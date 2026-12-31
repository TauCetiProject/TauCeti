/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Regular
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Quotient groups of diagonalizable affine groups

A finite-type commutative Hopf algebra over a field is the coordinate algebra of a
diagonalizable group exactly when its group-like elements span it. This condition is reflected
by injective morphisms: a Hopf algebra that embeds in a group algebra is a subcoalgebra of it,
hence is spanned by the group-like elements it contains.

Contravariantly, an injective coordinate morphism `O(Q) → O(G)` presents `Q` as a quotient group
of `G`, so the main result is the coordinate-algebra form of the fact that every quotient group
of a diagonalizable affine group is diagonalizable. It applies in particular to the quotient
`G ⧸ N` by a closed subgroup, whose coordinate algebra is the Hopf subalgebra of coinvariants.
Every closed subgroup `N` is normal, since `G` is commutative
(`TauCeti.HopfIdeal.isNormal_of_groupLikeSetSpan_eq_top`), and the functions on `G` invariant
under `N` are spanned by the characters of `G` that are trivial on `N`
(`TauCeti.HopfIdeal.toSubmodule_coinvariants_eq_span_groupLike`).

The group `G` need not be reduced, so the finite generation of the coinvariants is part of the
statement: it comes from the group-like elements, not from the general quotient theory of
geometrically reduced groups.

## Main declarations

* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.of_injective`: an injective morphism of
  finite-type commutative Hopf algebras reflects the diagonalizable coordinate property.
* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.finiteType_coinvariants`: the
  coinvariants of a Hopf ideal in a diagonalizable coordinate algebra are of finite type.
* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.coinvariants`: the quotient of a
  diagonalizable group by a closed subgroup is diagonalizable.
* `BialgHom.exists_submonoid_surjective_mapDomainBialgHom_comp_eq`: a morphism of bialgebras
  `H → k[X]` factors as a surjection `H → k[N]`, for a submonoid `N` of `X`, followed by the
  inclusion.
* `BialgHom.exists_surjective_mapDomainBialgHom_comp_eq`: a morphism from a
  diagonalizable group `D(X)` to an affine group factors as a quotient map `D(X) → D(M)` followed
  by a closed immersion.
* `BialgHom.exists_fg_mapDomainBialgHom_comp_eq`: over a commutative semiring, a morphism from
  `D(X)` to an affine monoid of finite type factors through `D(M)` for a finitely generated subgroup
  `M` of `X`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9(c).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace DiagonalizableGroup.groupLikeSpannedProperty

variable (k : Type u) [Field k]

/-- An injective morphism of finite-type commutative Hopf algebras reflects spanning by
group-like elements. Contravariantly, this is closure of diagonalizable affine groups under
quotient groups presented by an injective coordinate morphism. -/
theorem of_injective (H K : FiniteTypeCommHopfAlgCat.{u, u} k) (f : H ⟶ K)
    (hf : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f))
    (hK : DiagonalizableGroup.groupLikeSpannedProperty k K) :
    DiagonalizableGroup.groupLikeSpannedProperty k H := by
  rw [DiagonalizableGroup.groupLikeSpannedProperty_iff] at hK ⊢
  exact CoalgHom.groupLikeSetSpan_eq_top_of_injective
    (FiniteTypeCommHopfAlgCat.toBialgHom f).toCoalgHom hf hK

variable {k} {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The coinvariants of a Hopf ideal in a finite-type commutative Hopf algebra spanned by its
group-like elements are finitely generated as an algebra. The Hopf algebra need not be reduced. -/
theorem finiteType_coinvariants (hH : DiagonalizableGroup.groupLikeSpannedProperty k H)
    (I : HopfIdeal k H) : Algebra.FiniteType k I.coinvariants :=
  have hH' := (DiagonalizableGroup.groupLikeSpannedProperty_iff k H).mp hH
  have hI := HopfIdeal.isNormal_of_groupLikeSetSpan_eq_top hH' I
  letI : HopfAlgebra k I.coinvariants := hI.isHopfSubalgebra_coinvariants.hopfAlgebra
  (CommHopfAlgCat.coinvariantsι hI).hom.finiteType_of_injective_of_groupLikeSetSpan_eq_top
    (CommHopfAlgCat.hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants) hH'

/-- **Quotient groups of diagonalizable groups are diagonalizable.** The coinvariants of a Hopf
ideal in a finite-type commutative Hopf algebra spanned by its group-like elements are again
spanned by their group-like elements. Contravariantly, the quotient `G ⧸ N` of a diagonalizable
affine group by a closed subgroup is diagonalizable. Every Hopf ideal `I` is normal here, by
`TauCeti.HopfIdeal.isNormal_of_groupLikeSetSpan_eq_top`; the statement holds for any proof `hI`
of that fact. -/
theorem coinvariants (hH : DiagonalizableGroup.groupLikeSpannedProperty k H)
    {I : HopfIdeal k H} (hI : I.IsNormal) :
    DiagonalizableGroup.groupLikeSpannedProperty k
      ⟨CommHopfAlgCat.coinvariants hI,
        (finiteTypeCommHopfAlgProperty_iff _).mpr (finiteType_coinvariants hH I)⟩ :=
  of_injective k _ H (ObjectProperty.homMk (CommHopfAlgCat.coinvariantsι hI))
    (CommHopfAlgCat.hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants) hH

end DiagonalizableGroup.groupLikeSpannedProperty

namespace DiagonalizableGroup

/-- **The image of a morphism to a monoid algebra.** Every morphism `f : H → k[X]` of bialgebras
over a field is a surjective morphism onto `k[N]` followed by the inclusion, for a submonoid `N` of
`X`. If `H` is a Hopf algebra and `X` is a group, then `N` can be taken to be a subgroup
(`BialgHom.exists_surjective_mapDomainBialgHom_comp_eq`). -/
theorem _root_.BialgHom.exists_submonoid_surjective_mapDomainBialgHom_comp_eq {k H X : Type*}
    [Field k] [Ring H] [Bialgebra k H] [Monoid X] (f : H →ₐc[k] MonoidAlgebra k X) :
    ∃ (N : Submonoid X) (g : H →ₐc[k] MonoidAlgebra k N), Function.Surjective g ∧
      (MonoidAlgebra.mapDomainBialgHom k N.subtype).comp g = f := by
  classical
  let N : Submonoid X :=
    { carrier := {x | MonoidAlgebra.single x 1 ∈ Set.range f}
      mul_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a * b, by rw [map_mul, ha, hb, MonoidAlgebra.single_mul_single, one_mul]⟩
      one_mem' := ⟨1, by rw [map_one, MonoidAlgebra.one_def]⟩ }
  have hf (h : H) : f h ∈ (MonoidAlgebra.mapDomainBialgHom k N.subtype :
      MonoidAlgebra k N →ₐ[k] MonoidAlgebra k X).range := by
    refine (isInternal_weightSpace H f.toCoalgHom).induction (fun x c hc ↦ ?_)
      (by rw [map_zero]; exact zero_mem _) (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb) h
    have hc' : f c = Coalgebra.counit (R := k) c • MonoidAlgebra.single x (1 : k) :=
      map_eq_counit_smul_single_of_mem_weightSpace f.toCoalgHom hc
    rw [hc']
    by_cases h0 : Coalgebra.counit (R := k) c = 0
    · rw [h0, zero_smul]
      exact zero_mem _
    · have hx : x ∈ N := ⟨(Coalgebra.counit (R := k) c)⁻¹ • c, by
        rw [map_smul, hc', inv_smul_smul₀ h0]⟩
      exact Subalgebra.smul_mem _
        ((AlgHom.mem_range _).2 ⟨MonoidAlgebra.single ⟨x, hx⟩ 1, by simp⟩) _
  have hinj := MonoidAlgebra.mapDomainBialgHom_injective_of_injective k N.subtype_injective
  have hcomp := f.codRestrictOfInjective_comp _ hinj hf
  refine ⟨N, f.codRestrictOfInjective _ hinj hf, ?_, hcomp⟩
  refine LinearMap.surjective_of_span_range_eq_top
    (f.codRestrictOfInjective _ hinj hf : H →ₐ[k] MonoidAlgebra k N).toLinearMap
    (MonoidAlgebra.basis N k).span_eq fun x ↦ ?_
  obtain ⟨a, ha⟩ := x.property
  refine ⟨a, hinj ?_⟩
  rw [AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, BialgHom.codRestrictOfInjective_comp_apply,
    ha]
  simp

/-- **The image of a diagonalizable group.** Every morphism `f : H → k[X]` of Hopf algebras over a
field is a surjective morphism onto `k[M]` followed by the inclusion, for a subgroup `M` of `X`.
Contravariantly, a morphism from the diagonalizable group `D(X)` to `Spec H` factors as the quotient
map `D(X) → D(M)` followed by a closed immersion. -/
theorem _root_.BialgHom.exists_surjective_mapDomainBialgHom_comp_eq {k H X : Type*} [Field k]
    [Ring H] [HopfAlgebra k H] [Group X] (f : H →ₐc[k] MonoidAlgebra k X) :
    ∃ (M : Subgroup X) (g : H →ₐc[k] MonoidAlgebra k M), Function.Surjective g ∧
      (MonoidAlgebra.mapDomainBialgHom k M.subtype).comp g = f := by
  obtain ⟨N, g, hg, rfl⟩ := f.exists_submonoid_surjective_mapDomainBialgHom_comp_eq
  -- The antipode sends the group-like element of `x` to that of `x⁻¹`.
  have hN {x : X} (hx : x ∈ N) : x⁻¹ ∈ N := by
    obtain ⟨a, ha⟩ := hg (MonoidAlgebra.single ⟨x, hx⟩ 1)
    have h : MonoidAlgebra.mapDomain N.subtype (g (HopfAlgebra.antipode k a)) =
        MonoidAlgebra.single x⁻¹ (1 : k) := by
      rw [← MonoidAlgebra.coe_mapDomainBialgHom, ← BialgHom.comp_apply,
        BialgHomClass.map_antipode, BialgHom.comp_apply, ha]
      simp
    obtain ⟨y, hy⟩ := (MonoidAlgebra.mem_range_mapDomain_iff _).1 ⟨_, h⟩ x⁻¹ (by simp)
    exact hy ▸ y.property
  let M : Subgroup X := { N with inv_mem' := hN }
  let e : N →* M := N.subtype.codRestrict M fun x ↦ x.property
  refine ⟨M, (MonoidAlgebra.mapDomainBialgHom k e).comp g, ?_, ?_⟩
  · exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      fun x ↦ ⟨⟨x, x.property⟩, rfl⟩).comp hg
  · rw [← BialgHom.comp_assoc, ← MonoidAlgebra.mapDomainBialgHom_comp]
    congr 1

/-- **Reduction to finitely generated character groups.** Let `H` be a bialgebra of finite type over
a commutative semiring `R`. Every morphism `f : H → R[X]` of bialgebras is a morphism to `R[M]`
followed by the inclusion, for a finitely generated subgroup `M` of `X`. Over a field and for a Hopf
algebra `H`, the subgroup can be chosen so that the first morphism is surjective, by
`BialgHom.exists_surjective_mapDomainBialgHom_comp_eq`. -/
theorem _root_.BialgHom.exists_fg_mapDomainBialgHom_comp_eq {R H X : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Algebra.FiniteType R H] [Group X]
    (f : H →ₐc[R] MonoidAlgebra R X) :
    ∃ (M : Subgroup X) (_ : M.FG) (g : H →ₐc[R] MonoidAlgebra R M),
      (MonoidAlgebra.mapDomainBialgHom R M.subtype).comp g = f := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  obtain ⟨M, hM, hsM⟩ := MonoidAlgebra.exists_fg_forall_mem_range_mapDomain (s.image f)
  let i := MonoidAlgebra.mapDomainBialgHom R M.subtype
  have hle : Algebra.adjoin R (s : Set H) ≤
      (i : MonoidAlgebra R M →ₐ[R] MonoidAlgebra R X).range.comap (f : H →ₐ[R] _) :=
    Algebra.adjoin_le fun h hh ↦ by
      obtain ⟨y, hy⟩ := hsM _ (Finset.mem_image_of_mem f hh)
      exact ⟨y, (congrFun (MonoidAlgebra.coe_mapDomainBialgHom R M.subtype) y).trans hy⟩
  have hinj := MonoidAlgebra.mapDomainBialgHom_injective_of_injective R M.subtype_injective
  exact ⟨M, hM, f.codRestrictOfInjective i hinj fun h ↦ hle (hs ▸ Algebra.mem_top),
    f.codRestrictOfInjective_comp _ _ _⟩

end DiagonalizableGroup

end TauCeti
