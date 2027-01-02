/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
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

In the other direction, let `k` be an arbitrary field and `L / k` an algebraic extension. A closed
subgroup of `G` which becomes a maximal torus of `G_L` is a maximal torus of `G`, and here it need
not be assumed to be a torus over `k`. This applies to the absolute root datum of a reductive group
(`TauCeti.AbsoluteRootData`), whose torus is given only as maximal over the algebraic closure.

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
* `TauCeti.HopfIdeal.IsMaximalTorus.of_baseChange_of_isAlgebraic`: a closed subgroup which becomes a
  maximal torus after an algebraic extension is a maximal torus.
* `TauCeti.HopfIdeal.IsMaximalTorus.baseChange_of_baseChange_of_isAlgClosed`: a closed subgroup
  which becomes a maximal torus over an algebraic closure becomes one over every field extension.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_of_maximal_points`: a split torus over a
  ring is maximal on a geometric fiber if its points there are a maximal commutative subgroup.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_map_of_le`: a closed subgroup which becomes
  a maximal torus over an extension field also does so inside every closed subgroup containing it.
* `TauCeti.HopfIdeal.IsMaximalTorus.mapScalarsHopfIdeal_algEquiv`: maximal tori are transported
  along isomorphisms of extension fields, in particular along automorphisms. See also
  `TauCeti.HopfIdeal.isMaximalTorus_mapScalarsHopfIdeal_algEquiv_iff`.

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
  have hT := hI.torus
  -- Over an algebraic closure of `K`, use the specialization argument.
  have hclosed (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L] :
      IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :=
    (isMaximalTorus_iff _ _ _).mpr ⟨torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal L hT,
      fun J hJ hJI ↦ le_of_isMaximalTorus_of_isAlgClosed L hI J hJ hJI⟩
  -- Then descend from the algebraic closure to `K`.
  let e := CommHopfAlgCat.baseChangeTowerIso (E := K) k (AlgebraicClosure K) H
  refine isMaximalTorus_of_baseChange _ _ e
    (torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal K hT) ?_
    (hclosed (AlgebraicClosure K))
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := K) k (AlgebraicClosure K) I]
  exact map_comapOfSurjective _ _ _

/-- **Being a maximal torus descends along an algebraic extension.** In contrast to
`TauCeti.HopfIdeal.isMaximalTorus_of_baseChange`, the closed subgroup is not assumed to be a torus
over the smaller field. -/
theorem IsMaximalTorus.of_baseChange_of_isAlgebraic {L : Type u} [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L]
    (hI : IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)) : IsMaximalTorus k H I :=
  isMaximalTorus_of_baseChange I _ (Iso.refl _)
    (.of_quotient_baseChangeHopfIdeal hI.torus) (map_id _) hI

/-- **Maximality over an algebraic closure gives maximality over every extension.** If a closed
subgroup of `G` becomes a maximal torus over an algebraically closed algebraic extension `Ω` of `k`,
then it becomes one over every field extension `K` of `k`. -/
theorem IsMaximalTorus.baseChange_of_baseChange_of_isAlgClosed {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
    (hI : IsMaximalTorus Ω (CommHopfAlgCat.baseChange (K := Ω) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) I)) (K : Type u) [Field K] [Algebra k K] :
    IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  -- Embed `Ω` into an algebraic closure of `K`, and descend from there to `K`.
  let f : Ω →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra Ω (AlgebraicClosure K) := f.toAlgebra
  have : IsScalarTower k Ω (AlgebraicClosure K) := .of_algebraMap_eq' f.comp_algebraMap.symm
  exact .of_baseChange_of_isAlgebraic (L := AlgebraicClosure K) <|
    (isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := K) _).mpr <|
      (isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := Ω) _).mp (hI.baseChange _)

/-- Let `I` and `S` cut out closed subgroups of `G`, the first contained in the second. If the
subgroup cut out by `I` becomes a maximal torus of `G` over an extension field `K`, then over `K` it
is also a maximal torus of the subgroup cut out by `S`. -/
theorem isMaximalTorus_baseChangeHopfIdeal_map_of_le {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {H : FiniteTypeCommHopfAlgCat.{u, u} R} {S I : HopfIdeal R H}
    (hI : IsMaximalTorus K (CommHopfAlgCat.baseChange H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal I)) (hSI : S ≤ I) :
    IsMaximalTorus K (CommHopfAlgCat.baseChange (FiniteTypeCommHopfAlgCat.quotient H S).obj)
      (CommHopfAlgCat.baseChangeHopfIdeal
        (I.map (Bialgebra.Quotient.mkBialgHom S.toIdeal))) := by
  refine IsMaximalTorus.of_comapOfSurjective
    (FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) (FiniteTypeCommHopfAlgCat.mkQuotient H S))
    (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ S)) ?_
  exact (CommHopfAlgCat.comapOfSurjective_baseChangeHopfIdeal_map_mkBialgHom
    (K := K) hSI).symm ▸ hI

/-- **Transport of maximal tori along an isomorphism of extension fields.** Let `e : K ≃ₐ[R] L` be
an `R`-algebra isomorphism of fields, for instance an automorphism of an algebraic closure of a
field `R`. The transport along `e` of a maximal torus of `G_K` is a maximal torus of `G_L`. -/
theorem IsMaximalTorus.mapScalarsHopfIdeal_algEquiv {R K L : Type u} [CommRing R] [Field K]
    [Field L] [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L) {H : _root_.CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)}
    (hI : IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H) I) :
    IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.mapScalarsHopfIdeal (e : K →ₐ[R] L) I) := by
  let G : FiniteTypeCommHopfAlgCat.{u, u} R := FiniteTypeCommHopfAlgCat.of R H
  refine (isMaximalTorus_iff _ _ _).mpr
    ⟨torusCommHopfAlgProperty.quotient_mapScalarsHopfIdeal (H := G) (e : K →ₐ[R] L) hI.torus,
      fun J hJ hJI ↦ ?_⟩
  -- A torus containing the transport of `I` comes from a torus containing `I`.
  have h := ((isMaximalTorus_iff _ _ _).mp hI).2 _
    (torusCommHopfAlgProperty.quotient_mapScalarsHopfIdeal (H := G) (e.symm : L →ₐ[R] K) hJ) (by
      simpa using CommHopfAlgCat.mapScalarsHopfIdeal_mono (e.symm : L →ₐ[R] K) hJI)
  simpa using CommHopfAlgCat.mapScalarsHopfIdeal_mono (e : K →ₐ[R] L) h

/-- Transport along an isomorphism of extension fields preserves and reflects maximal tori.

This is not a `simp` lemma: `isMaximalTorus_iff` unfolds `IsMaximalTorus` on the left-hand
side, so the statement is never in `simp`-normal form. -/
theorem isMaximalTorus_mapScalarsHopfIdeal_algEquiv_iff {R K L : Type u} [CommRing R]
    [Field K] [Field L] [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L)
    {H : _root_.CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)} :
    IsMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.mapScalarsHopfIdeal (e : K →ₐ[R] L) I) ↔
      IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H) I :=
  ⟨fun h ↦ by simpa using h.mapScalarsHopfIdeal_algEquiv e.symm,
    fun h ↦ h.mapScalarsHopfIdeal_algEquiv e⟩

end HopfIdeal

end TauCeti
