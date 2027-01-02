/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Maximal tori in Hopf coordinates

A closed subgroup of an affine group is encoded contravariantly by a Hopf ideal in its
coordinate algebra. This file defines a maximal torus to be a torus closed subgroup which is
not properly contained in another torus. Thus, if `I` is maximal and `J ≤ I` defines a torus,
then `I = J`.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus`: maximality among torus Hopf ideals.
* `TauCeti.HopfIdeal.isMaximalTorus_bot`: a torus is its own maximal torus.
* `TauCeti.HopfIdeal.isMaximalTorus_iff_minimal_comapOfSurjective` and
  `TauCeti.HopfIdeal.isMaximalTorus_map_mkBialgHom_iff_minimal`: the maximal tori of a closed
  subgroup are the tori of `G` that are maximal among those contained in it.
* `TauCeti.HopfIdeal.isMaximalTorus_of_maximal_points`: maximal commutativity of geometric
  points implies maximality of a torus.
* `TauCeti.HopfIdeal.isMaximalTorus_of_baseChange`: maximality descends along any
  field extension, allowing an isomorphism of the base-changed ambient coordinate Hopf algebra.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff`: maximality after
  base change along a tower may be tested in one step or in two steps.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§12 and 17.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.

The isomorphism-invariance API follows the formal organization of
`TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism` and
`TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Isomorphism`.
The transfer to a closed subgroup follows
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.of_comapOfSurjective` and
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.map_of_le` in `Borel/Subgroup.lean`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace HopfIdeal

/-- A Hopf ideal defines a maximal torus when its quotient coordinate Hopf algebra is a torus
and every torus closed subgroup containing it is equal to it.

Because coordinate rings reverse arrows, `J ≤ I` says that the subgroup cut out by `I` is
contained in the subgroup cut out by `J`. -/
def IsMaximalTorus (k : Type u) [Field k] (H : _root_.CommHopfAlgCat.{u} k)
    [Algebra.FiniteType k H] (I : HopfIdeal k H) : Prop :=
  Minimal (fun J : HopfIdeal k H ↦
    torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ J)) I

/-- The Hopf-ideal criterion for a maximal torus: the quotient is a torus and no strictly larger
torus closed subgroup contains it. -/
@[simp]
theorem isMaximalTorus_iff (k : Type u) [Field k] (H : _root_.CommHopfAlgCat.{u} k)
    [Algebra.FiniteType k H] (I : HopfIdeal k H) :
    IsMaximalTorus k H I ↔
      torusCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.quotient
            ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I) ∧
        ∀ J : HopfIdeal k H,
          torusCommHopfAlgProperty k
              (FiniteTypeCommHopfAlgCat.quotient
                ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ J) →
            J ≤ I → I ≤ J :=
  Iff.rfl

/-- **A torus is its own maximal torus.** -/
theorem isMaximalTorus_bot {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : torusCommHopfAlgProperty k H) : IsMaximalTorus k H.obj ⊥ :=
  (isMaximalTorus_iff _ _ _).mpr ⟨(torusCommHopfAlgProperty k).prop_of_iso
    (FiniteTypeCommHopfAlgCat.quotientBotIso H).symm hH, fun _ _ _ ↦ bot_le⟩

/-- **A torus is its own maximal torus after every field extension.** -/
theorem isMaximalTorus_baseChangeHopfIdeal_bot {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : torusCommHopfAlgProperty k H)
    (K : Type u) [Field K] [Algebra k K] :
    IsMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) ⊥) := by
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact isMaximalTorus_bot (hH.baseChange K)

/-- A torus `T` in an affine group `H` over `k` is maximal if, for an algebraically closed
extension `K` of `k`, an injective homomorphism from the `K`-points of `H` into a group `G` maps
the `K`-points of `T` onto a maximal commutative subgroup of `G`. The base field itself need not
be algebraically closed. -/
theorem isMaximalTorus_of_maximal_points {k : Type u} [Field k]
    {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (T : HopfIdeal k H)
    (hT : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ T))
    {G : Type*} [Group G]
    (φ : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k K) →* G)
    (hφ : Function.Injective φ) {S : Subgroup G}
    (hpoints : (CommHopfAlgCat.quotientPointsSubgroup H T (CommAlgCat.of k K)).map φ = S)
    (hmax : ∀ (P : Subgroup G) [IsMulCommutative P], S ≤ P → P = S) :
    IsMaximalTorus k H T := by
  rw [isMaximalTorus_iff]
  refine ⟨hT, ?_⟩
  intro I hI hIT
  let _ : IsReduced (CommHopfAlgCat.quotient H I) := hI.geometricallyReduced.isReduced
  let _ : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H I) := hI.isCocomm k _
  exact (eq_of_le_of_isCocomm_of_maximal_points T φ hφ hpoints hmax I hIT).ge

/-- **The maximal tori of a closed subgroup.** Let `f : H ⟶ K` be a surjective morphism of
coordinate Hopf algebras, so that `K` is the coordinate algebra of a closed subgroup `Z` of the
group `G` of `H`. The maximal tori of `Z` are the tori of `G` that are maximal among those contained
in `Z`. -/
theorem isMaximalTorus_iff_minimal_comapOfSurjective {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f)) (J : HopfIdeal k K.obj) :
    IsMaximalTorus k K.obj J ↔
      Minimal (fun I : HopfIdeal k H.obj ↦
        torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) ∧
          kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf ≤ I)
        (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf) := by
  have hker (I : HopfIdeal k K.obj) : kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf ≤
      I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf := by
    simpa only [coe_relIsoOfSurjective_apply] using (relIsoOfSurjective _ hf I).property
  -- A torus of `G` that is contained in `Z` comes from a torus of `Z`.
  have hrange (I : HopfIdeal k H.obj)
      (hI : kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf ≤ I) :
      ∃ I' : HopfIdeal k K.obj,
        I'.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf = I := by
    obtain ⟨I', hI'⟩ := (relIsoOfSurjective _ hf).surjective ⟨I, hI⟩
    exact ⟨I', by rw [← coe_relIsoOfSurjective_apply, hI']⟩
  have h := (OrderEmbedding.ofMapLEIff _ fun _ _ ↦
    comapOfSurjective_le_comapOfSurjective_iff _ hf).minimal_apply_mem_iff (x := J)
      (t := {I | torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) ∧
        kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf ≤ I}) fun I hI ↦ hrange I hI.2
  simp only [OrderEmbedding.coe_ofMapLEIff, Set.mem_ofPred_eq, hker, and_true,
    torusCommHopfAlgProperty_quotient_comapOfSurjective_iff f hf] at h
  rw [h, IsMaximalTorus]

/-- The maximal tori of the closed subgroup cut out by `Z`, for a torus that is given as a closed
subgroup of `G`: it is maximal among the tori of `G` contained in that subgroup. -/
theorem isMaximalTorus_map_mkBialgHom_iff_minimal {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {Z I : HopfIdeal k H.obj} (hZI : Z ≤ I) :
    IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient H Z).obj
        (I.map (Bialgebra.Quotient.mkBialgHom Z.toIdeal)) ↔
      Minimal (fun J : HopfIdeal k H.obj ↦
        torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧ Z ≤ J) I := by
  have h := isMaximalTorus_iff_minimal_comapOfSurjective (FiniteTypeCommHopfAlgCat.mkQuotient H Z)
    (CommHopfAlgCat.mkQuotient_surjective _ _) (I.map (Bialgebra.Quotient.mkBialgHom Z.toIdeal))
  simpa only [FiniteTypeCommHopfAlgCat.toBialgHom, FiniteTypeCommHopfAlgCat.mkQuotient,
    ObjectProperty.homMk_hom, CommHopfAlgCat.hom_mkQuotient, kerOfSurjective_mkBialgHom,
    comapOfSurjective_map_mkBialgHom hZI] using h

namespace IsMaximalTorus

variable {k : Type u} [Field k]
variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k K.obj}

/-- A maximal torus is a torus. -/
theorem torus {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G] {J : HopfIdeal k G}
    (hJ : IsMaximalTorus k G J) :
    torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨G, (finiteTypeCommHopfAlgProperty_iff G).2 inferInstance⟩ J) :=
  ((isMaximalTorus_iff _ _ _).mp hJ).1

/-- Pulling a maximal torus back across an ambient Hopf-algebra isomorphism gives a maximal
torus in the source. -/
theorem comapOfIso (hI : IsMaximalTorus k K.obj I) (e : H ≅ K) :
    IsMaximalTorus k H.obj
      (I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        (ConcreteCategory.bijective_of_isIso e.hom).2) := by
  exact FiniteTypeCommHopfAlgCat.minimal_quotientProperty_comapOfIso
    (torusCommHopfAlgProperty k) I hI e

open FiniteTypeCommHopfAlgCat in
/-- Maximal-torus status is invariant under pulling the defining ideal back across an ambient
Hopf-algebra isomorphism. -/
theorem comapOfIso_iff (e : H ≅ K) (I : HopfIdeal k K.obj) :
    IsMaximalTorus k H.obj
        (I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
          (ConcreteCategory.bijective_of_isIso e.hom).2) ↔
      IsMaximalTorus k K.obj I := by
  constructor
  · intro hI
    simpa only [HopfIdeal.comapOfSurjective_comapOfSurjective, ← toBialgHom_comp,
      Iso.symm_hom, e.inv_hom_id, toBialgHom_id, HopfIdeal.comapOfSurjective_id]
      using hI.comapOfIso e.symm
  · exact fun hI ↦ hI.comapOfIso e

/-- **A maximal torus of `G` inside a closed subgroup is a maximal torus of that subgroup.** Let
`f : H ⟶ K` be a surjective morphism of coordinate Hopf algebras, so that `K` is the coordinate
algebra of a closed subgroup of the group of `H`. If the inverse image of `J` is a maximal torus
of the ambient group, then `J` is a maximal torus of the closed subgroup. -/
theorem of_comapOfSurjective (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f)) {J : HopfIdeal k K.obj}
    (hJ : IsMaximalTorus k H.obj
      (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf)) :
    IsMaximalTorus k K.obj J :=
  (isMaximalTorus_iff_minimal_comapOfSurjective f hf J).mpr <|
    Minimal.mono hJ (fun _ h ↦ h.1) ⟨hJ.torus, by
      simpa only [coe_relIsoOfSurjective_apply] using (relIsoOfSurjective _ hf J).property⟩

/-- A maximal torus of `G` contained in the closed subgroup cut out by `I` is a maximal torus of
that closed subgroup. Hopf ideal order reverses inclusion of the represented subgroups. -/
theorem map_of_le {I J : HopfIdeal k H.obj} (hJ : IsMaximalTorus k H.obj J) (hIJ : I ≤ J) :
    IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient H I).obj
      (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)) :=
  (isMaximalTorus_map_mkBialgHom_iff_minimal hIJ).mpr <|
    Minimal.mono hJ (fun _ h ↦ h.1) ⟨hJ.torus, hIJ⟩

end IsMaximalTorus

/-- **Maximality of a torus descends along any field extension.** If `I` cuts out a torus over
`k` and its base change to `K`, transported along an isomorphism `e` of the ambient coordinate
Hopf algebra, is a maximal torus over `K`, then `I` is a maximal torus over `k`. -/
theorem isMaximalTorus_of_baseChange {k : Type u} [Field k]
    {K : Type u} [Field K] [Algebra k K]
    {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {H' : _root_.CommHopfAlgCat.{u} K}
    [Algebra.FiniteType K H']
    (I : HopfIdeal k H) (I' : HopfIdeal K H')
    (e : CommHopfAlgCat.baseChange (K := K) H ≅ H')
    (hI : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I))
    (hmap : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).map e.hom.hom = I')
    (hmax : IsMaximalTorus K H' I') :
    IsMaximalTorus k H I := by
  -- A competing torus is base-changed, compared over the extension, and the resulting
  -- containment is descended along the faithfully flat extension `k → K`.
  rw [isMaximalTorus_iff]
  refine ⟨hI, ?_⟩
  intro J hJ hJI
  let Hft : FiniteTypeCommHopfAlgCat k :=
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  let H'ft : FiniteTypeCommHopfAlgCat K :=
    ⟨H', (finiteTypeCommHopfAlgProperty_iff H').2 inferInstance⟩
  let JK := (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).map e.hom.hom
  have hmapJ : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).map e.hom.hom = JK := rfl
  let qIso : FiniteTypeCommHopfAlgCat.baseChange (K := K)
        (FiniteTypeCommHopfAlgCat.quotient Hft J) ≅
      FiniteTypeCommHopfAlgCat.quotient H'ft JK :=
    ObjectProperty.isoMk _
      (CommHopfAlgCat.quotientBaseChangeIsoOfMapEq J JK e hmapJ)
  have hJK : torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient H'ft JK) :=
    (torusCommHopfAlgProperty K).prop_of_iso qIso (hJ.baseChange K)
  have hJKI : JK ≤ I' := by
    rw [← hmap]
    exact HopfIdeal.map_mono e.hom.hom (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI)
  rw [isMaximalTorus_iff] at hmax
  have hIJK : I' ≤ JK := hmax.2 JK hJK hJKI
  have he : Function.Bijective e.hom.hom := ConcreteCategory.bijective_of_isIso e.hom
  have hbase :
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) I ≤
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J := by
    have hcomap := HopfIdeal.comapOfSurjective_mono e.hom.hom he.2 hIJK
    rw [← hmap, HopfIdeal.comapOfSurjective_map_of_bijective _ _ he,
      HopfIdeal.comapOfSurjective_map_of_bijective _ _ he] at hcomap
    exact hcomap
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff (algebraMap k K).injective).mp hbase

/-- Being a maximal torus after base change along a tower `R → E → K` may be tested in one step or
in two steps. -/
theorem isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff {R E : Type u} [CommRing R]
    [CommRing E] [Algebra R E] (K : Type u) [Field K] [Algebra R K] [Algebra E K]
    [IsScalarTower R E K] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
    {I : HopfIdeal R H} :
    IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.baseChange (K := E) H))
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := E) I)) ↔
      IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  let e := FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) R K
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := E) R K I]
  simpa only [e, FiniteTypeCommHopfAlgCat.toBialgHom,
    FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_hom] using
    IsMaximalTorus.comapOfIso_iff e (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)

end HopfIdeal

end TauCeti
