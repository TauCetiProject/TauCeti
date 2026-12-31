/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Specialization
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.RingTheory.Noetherian.Hopfian

/-!
# Maximal tori and field extensions

Let `k` be an algebraically closed field and `T` a maximal torus of an affine group `G` of finite
type over `k`. This file proves that the base change `T_K` is a maximal torus of `G_K` for every
field extension `K` of `k`. Together with `TauCeti.HopfIdeal.isMaximalTorus_of_baseChange`, which
descends maximality of a torus along any field extension, maximality of a torus over an
algebraically closed field is thus insensitive to extension of the field.

In the other direction, let `k` be an arbitrary field and `L / k` a field extension. A closed
subgroup of `G` which becomes a maximal torus of `G_L` is a maximal torus of `G`, and here it need
not be assumed to be a torus over `k`. This applies to the absolute root datum of a reductive group
(`TauCeti.AbsoluteRootData`), whose torus is given only as maximal over the algebraic closure.
Combining both directions, a closed subgroup of `G` which becomes a maximal torus over one
algebraically closed extension of `k` becomes a maximal torus over every extension field of `k`.

Finally, let `T` be a closed subgroup of an affine group of finite type over a commutative ring `R`
which is a split torus. If its points over an algebraically closed `R`-algebra `k` are a maximal
commutative subgroup, then its base change to `k` is a maximal torus.

The proof of the first statement is as follows.

For `K` algebraically closed, let `T' ⊇ T_K` be a torus of `G_K`. It is split, so it is the image
of a closed immersion of a split torus `D(ℤ^s)`. By
`TauCeti.DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange` this closed
immersion specializes to a closed immersion of `D(ℤ^s)` over `k` whose image contains `T`; by
maximality its image is `T`, so `T` has rank `s`. Then `T_K ⊆ T'` is a closed immersion of a split
torus of rank `s` into another, and a surjective endomorphism of the Noetherian ring `K[ℤ^s]` is
injective (`RingHom.injective_of_surjective_of_isNoetherianRing`), so `T_K = T'`. A general field
`K` reduces to its algebraic closure by descent.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.baseChange`: over an algebraically closed field, a maximal
  torus stays maximal after any field extension.
* `TauCeti.HopfIdeal.IsMaximalTorus.of_baseChange`: a closed subgroup which becomes a maximal
  torus after a field extension is a maximal torus.
* `TauCeti.HopfIdeal.IsMaximalTorus.baseChangeHopfIdeal_of_isAlgClosed`: a closed subgroup which
  becomes a maximal torus over an algebraically closed extension becomes one over every extension
  field.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points`: a split torus over a
  ring is maximal on a geometric fiber if its points there are a maximal commutative subgroup.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* J. S. Milne, *Algebraic Groups* (2017), §17.
-/

public section

open CategoryTheory

namespace TauCeti

namespace HopfIdeal

universe u

/-- **Maximality of a split torus on a geometric fiber, from points.** Let `T` be a closed subgroup
of an affine group over a commutative ring `R` which is a split torus. If, for an algebraically
closed `R`-algebra `k`, an injective homomorphism `φ` from the `k`-points of the group into a group
`G` maps the `k`-points of `T` onto a maximal commutative subgroup of `G`, then the base change of
`T` to `k` is a maximal torus. -/
theorem isMaximalTorus_baseChangeHopfIdeal_of_maximal_points {R : Type u} [CommRing R]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] (k : Type u) [Field k] [Algebra R k]
    [IsAlgClosed k] (T : HopfIdeal R H)
    (hT : splitTorusCommHopfAlgProperty R
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of R H) T))
    {G : Type*} [Group G] (φ : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R k) →* G)
    (hφ : Function.Injective φ) {S : Subgroup G}
    (hpoints : (CommHopfAlgCat.quotientPointsSubgroup H T (CommAlgCat.of R k)).map φ = S)
    (hmax : ∀ (P : Subgroup G) [IsMulCommutative P], S ≤ P → P = S) :
    IsMaximalTorus k (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) T) := by
  -- The `k`-points of the fiber are the `k`-points of the group.
  let e : WithConv (H →ₐ[R] k) ≃* WithConv (CommHopfAlgCat.baseChange (K := k) H →ₐ[k] k) :=
    AlgHom.baseChangePointsMulEquiv (k := R) (K := k) (A := H) (R := k)
  have htorus : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H))
        (CommHopfAlgCat.baseChangeHopfIdeal (K := k) T)) :=
    (torusCommHopfAlgProperty k).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := k) T).symm)
      ((hT.baseChange k).torus k _)
  refine isMaximalTorus_of_maximal_points (K := k) _ htorus
    (φ.comp e.symm.toMonoidHom) (hφ.comp e.symm.injective) ?_ hmax
  rw [← hpoints, ← Subgroup.map_map]
  refine congrArg (Subgroup.map φ) ?_
  ext g
  exact (Subgroup.mem_map_equiv (f := e.symm)).trans
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
      (K := k) T g).symm

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {I : HopfIdeal k H}

/-- The step over an algebraically closed extension: every torus containing `T_K` is `T_K`. -/
private theorem le_of_isMaximalTorus_of_isAlgClosed [IsAlgClosed k] (K : Type u) [Field K]
    [Algebra k K] [IsAlgClosed K] (hI : IsMaximalTorus k H I)
    (J : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H))
    (hJ : torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨CommHopfAlgCat.baseChange (K := K) H,
          (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ J))
    (hJI : J ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I ≤ J := by
  rw [isMaximalTorus_iff] at hI
  -- The torus `T'` cut out by `J` is split, of some rank `s`.
  obtain ⟨s, ⟨q⟩⟩ :=
    (splitTorusCommHopfAlgProperty_iff K _).mp (torusCommHopfAlgProperty.split K _ hJ)
  let G := SplitTorus.characterGroup (ULift.{u} (Fin s))
  let e := ((ObjectProperty.ι _).mapIso q).symm
  let φ := CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H) J ≫ e.hom
  have hφ : Function.Surjective φ.hom := CommHopfAlgCat.mkQuotient_comp_hom_surjective e
  have hkerφ : kerOfSurjective φ.hom hφ = J := CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom e
  -- Specialized to `k`, a split torus of rank `s` contains `T`, so `T` is that torus.
  obtain ⟨ψ, hψ, hψI⟩ := DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange
    (G := G) I φ hφ (hkerφ.trans_le hJI)
  have hψtorus : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ (kerOfSurjective ψ.hom hψ)) :=
    splitTorusCommHopfAlgProperty.torus k _ ((splitTorusCommHopfAlgProperty_iff k _).mpr
      ⟨s, ⟨(ObjectProperty.isoMk _ (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso ψ hψ)).symm⟩⟩)
  have hψeq : kerOfSurjective ψ.hom hψ = I := le_antisymm hψI (hI.2 _ hψtorus hψI)
  -- Both `T'` and `T_K` are split tori of rank `s`, and `T_K ⊆ T'`.
  let r : CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ≅
        (DiagonalizableGroup.coordinateRing K G).obj :=
    CommHopfAlgCat.quotientBaseChangeIso (K := K) I ≪≫
      (CommHopfAlgCat.baseChangeFunctor (K := K)).mapIso
        (CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq ψ hψ hψeq) ≪≫
      DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso k K G
  let θ := q.hom.hom ≫ CommHopfAlgCat.quotientMapOfLe _ hJI ≫ r.hom
  have hθ : Function.Surjective θ.hom := by
    simp only [θ, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso r.hom).2.comp
      ((CommHopfAlgCat.quotientMapOfLe_surjective _ hJI).comp
        (ConcreteCategory.bijective_of_isIso q.hom.hom).2)
  have hinj : Function.Injective (CommHopfAlgCat.quotientMapOfLe _ hJI).hom := by
    -- `K[G]` is Noetherian, so its surjective endomorphism `θ` is injective.
    have : IsNoetherianRing (MonoidAlgebra K G) := Algebra.FiniteType.isNoetherianRing K _
    have h : Function.Injective θ.hom := RingHom.injective_of_surjective_of_isNoetherianRing
      (θ.hom : MonoidAlgebra K G →+* MonoidAlgebra K G) hθ
    simp only [θ, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at h
    intro x y hxy
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso q.hom.hom).2 x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso q.hom.hom).2 y
    exact congrArg _ (h (by simp only [Function.comp_apply, hxy]))
  exact ((CommHopfAlgCat.quotientMapOfLe_injective_iff _ hJI).mp hinj).ge

/-- **Being a maximal torus descends along a field extension.** In contrast to
`TauCeti.HopfIdeal.isMaximalTorus_of_baseChange`, the closed subgroup is not assumed to be a torus
over the smaller field. -/
theorem IsMaximalTorus.of_baseChange {L : Type u} [Field L] [Algebra k L]
    (hI : IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)) : IsMaximalTorus k H I :=
  isMaximalTorus_of_baseChange I _ (Iso.refl _)
    (.of_quotient_baseChangeHopfIdeal hI.torus) (map_id _) hI

/-- **Maximal tori stay maximal after a field extension of an algebraically closed field.** If `k`
is algebraically closed and `I` cuts out a maximal torus `T` of an affine group of finite type
over `k`, then for every field extension `K` of `k`, the base change of `I` cuts out a maximal
torus of the base-changed group: `T_K` is a maximal torus of `G_K`.

This is the converse of `TauCeti.HopfIdeal.isMaximalTorus_of_baseChange` when the smaller field is
algebraically closed. -/
theorem IsMaximalTorus.baseChange [IsAlgClosed k] (hI : IsMaximalTorus k H I) (K : Type u)
    [Field K] [Algebra k K] :
    IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  -- Over an algebraic closure of `K`, use the specialization argument.
  have hclosed (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L] :
      IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :=
    (isMaximalTorus_iff _ _ _).mpr
      ⟨torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal L hI.torus,
        fun J hJ hJI ↦ le_of_isMaximalTorus_of_isAlgClosed L hI J hJ hJI⟩
  -- Then descend from the algebraic closure to `K`.
  exact .of_baseChange ((isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := K)
    (AlgebraicClosure K)).mpr (hclosed (AlgebraicClosure K)))

/-- **Maximality of a torus on one geometric fiber gives it over every extension field.** Let `L`
be an algebraically closed extension of the field `k`. If a closed subgroup of an affine group of
finite type over `k` becomes a maximal torus over `L`, then it becomes a maximal torus over every
field extension `K` of `k`. Neither of `K` and `L` is assumed to contain the other. -/
theorem IsMaximalTorus.baseChangeHopfIdeal_of_isAlgClosed {L : Type u} [Field L] [Algebra k L]
    [IsAlgClosed L]
    (hI : IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)) (K : Type u) [Field K] [Algebra k K] :
    IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  let E := AlgebraicClosure k
  let Ω := AlgebraicClosure K
  let f : E →ₐ[k] L := IsAlgClosed.lift
  let g : E →ₐ[k] Ω := IsAlgClosed.lift
  let _ : Algebra E L := f.toAlgebra
  let _ : Algebra E Ω := g.toAlgebra
  have : IsScalarTower k E L := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower k E Ω := .of_algebraMap_eq' g.comp_algebraMap.symm
  -- Descend from `L` to the algebraic closure `E` of `k`, extend to `Ω`, and descend to `K`.
  have hE : IsMaximalTorus E (CommHopfAlgCat.baseChange (K := E) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := E) I) :=
    .of_baseChange ((isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := E) L).mpr hI)
  exact .of_baseChange ((isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := K) Ω).mpr
    ((isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := E) Ω).mp (hE.baseChange Ω)))

end HopfIdeal

end TauCeti
