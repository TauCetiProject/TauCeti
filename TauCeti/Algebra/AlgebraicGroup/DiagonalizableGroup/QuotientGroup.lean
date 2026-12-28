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
* `TauCeti.DiagonalizableGroup.exists_surjective_mapDomainBialgHom_comp_eq`: a morphism from a
  diagonalizable group `D(X)` to an affine group factors as a quotient map `D(X) → D(M)` followed
  by a closed immersion.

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

/-- **The image of a diagonalizable group.** Every morphism `f : H → k[X]` of Hopf algebras over a
field is a surjective morphism onto `k[M]` followed by the inclusion, for a subgroup `M` of `X`.
Contravariantly, a morphism from the diagonalizable group `D(X)` to `Spec H` factors as the quotient
map `D(X) → D(M)` followed by a closed immersion. -/
theorem exists_surjective_mapDomainBialgHom_comp_eq {k H X : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] [Group X] (f : H →ₐc[k] MonoidAlgebra k X) :
    ∃ (M : Subgroup X) (g : H →ₐc[k] MonoidAlgebra k M), Function.Surjective g ∧
      (MonoidAlgebra.mapDomainBialgHom k M.subtype).comp g = f := by
  classical
  let M : Subgroup X :=
    { carrier := {x | MonoidAlgebra.single x 1 ∈ Set.range f}
      mul_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a * b, by rw [map_mul, ha, hb, MonoidAlgebra.single_mul_single, one_mul]⟩
      one_mem' := ⟨1, by rw [map_one, MonoidAlgebra.one_def]⟩
      inv_mem' := by
        rintro x ⟨a, ha⟩
        exact ⟨HopfAlgebra.antipode k a, by
          rw [BialgHomClass.map_antipode, ha, MonoidAlgebra.antipode_single,
            HopfAlgebra.antipode_one]⟩ }
  have hf (h : H) : f h ∈ (MonoidAlgebra.mapDomainBialgHom k M.subtype :
      MonoidAlgebra k M →ₐ[k] MonoidAlgebra k X).range := by
    refine Submodule.iSup_induction _
      (motive := fun h ↦ f h ∈ (MonoidAlgebra.mapDomainBialgHom k M.subtype :
        MonoidAlgebra k M →ₐ[k] MonoidAlgebra k X).range)
      ((isInternal_weightSpace (V := H) f.toCoalgHom).submodule_iSup_eq_top.ge
        (Submodule.mem_top (x := h))) (fun x c hc ↦ ?_) (by rw [map_zero]; exact zero_mem _)
      fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb
    have hc' : f c = Coalgebra.counit (R := k) c • MonoidAlgebra.single x (1 : k) :=
      map_eq_counit_smul_single_of_mem_weightSpace f.toCoalgHom hc
    rw [hc']
    by_cases h0 : Coalgebra.counit (R := k) c = 0
    · rw [h0, zero_smul]
      exact zero_mem _
    · have hx : x ∈ M := ⟨(Coalgebra.counit (R := k) c)⁻¹ • c, by
        rw [map_smul, hc', inv_smul_smul₀ h0]⟩
      exact Subalgebra.smul_mem _
        ((AlgHom.mem_range _).2 ⟨MonoidAlgebra.single ⟨x, hx⟩ 1, by simp⟩) _
  have hinj := MonoidAlgebra.mapDomainBialgHom_injective_of_injective k M.subtype_injective
  have hcomp := f.codRestrictOfInjective_comp _ hinj hf
  refine ⟨M, f.codRestrictOfInjective _ hinj hf, fun p ↦ ?_, hcomp⟩
  induction p using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add p q hp hq =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hp hq
    exact ⟨a + b, map_add _ a b⟩
  | single x r =>
    obtain ⟨a, ha⟩ := x.property
    refine ⟨r • a, hinj ?_⟩
    rw [BialgHom.codRestrictOfInjective_comp_apply, map_smul, ha]
    simp

end DiagonalizableGroup

end TauCeti
