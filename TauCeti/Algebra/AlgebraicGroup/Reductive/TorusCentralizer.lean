/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.FixedVector
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Connected.Finite
import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.RegularCocharacter
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.TorusCentralizer
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Conjugation

/-!
# The centralizer of a maximal torus of a reductive group

Let `G` be a reductive group over a field `k` and let `T` be a split maximal torus of `G`. This
file proves that `C_G(T) = T`, as an equality of closed subgroup schemes and in every
characteristic. So the centralizer of `T` has no unipotent part, and every central subgroup scheme
of `G` lies in `T`.

In characteristic zero the statement can be read off the Lie algebra. The argument here does not
use the Lie algebra. Over an algebraically closed field it has two steps.

* The centralizer `C = C_G(T)` is smooth and connected, and its unipotent radical `U` is normalized
  by the normalizer of `T`. Every Borel subgroup `B` is the stabilizer of a line in a
  representation, and the orbit of that line is closed. The fixed point theorem for closed orbits
  then shows that `U` fixes the line, so `U ⊆ B`. Hence `U` lies in the solvable radical of `G`,
  which is a torus, and `U` is trivial. So `C` is reductive.
* The torus `T` is a central maximal torus of `C`. A maximal torus of the derived group of `C` then
  lies in `T`, so it is finite, hence trivial. This makes the derived group unipotent, hence
  trivial. So `C` is a torus, and `C = T` by maximality.

The general case follows by comparing points over an algebraic closure, since `C_G(T)` is smooth.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.eq_bot_of_isMaximalTorus_of_isCentral`: over an
  algebraically closed field, a reductive group with a central maximal torus is that torus.
* `TauCeti.SplitMaximalTorus.le_of_isBorelOverAlgClosed_of_unipotent`: a connected unipotent
  subgroup of `C_G(T)` normalized by `N_G(T)` lies in every Borel subgroup.
* `TauCeti.SplitMaximalTorus.reductive_quotient_centralizerHopfIdeal`: over an algebraically closed
  field, the centralizer of a maximal torus of a reductive group is reductive.
* `TauCeti.SplitMaximalTorus.centralizerHopfIdeal_eq_definingIdeal`: **the centralizer of a split
  maximal torus of a reductive group over a field is the torus.**

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 17, for the centralizer of a maximal torus and
  for Luna's proof of Chevalley's theorem on the unipotent radical.
* A. Borel, *Linear Algebraic Groups*, Section 13.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable {k : Type u} [Field k]

namespace reductiveCommHopfAlgProperty

variable [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- If a reductive group has a central maximal torus, then every maximal torus of its derived group
is trivial. -/
private theorem eq_augmentation_of_isMaximalTorus_derived (hH : reductiveCommHopfAlgProperty k H)
    {J : HopfIdeal k H.obj} (hJ : HopfIdeal.IsMaximalTorus k H.obj J) (hcent : J.IsCentral)
    {S : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H
      (CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj)).obj}
    (hS : HopfIdeal.IsMaximalTorus k _ S) : S = HopfIdeal.augmentation k _ := by
  let D := CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj
  -- As a central torus, `T` lies in the radical.
  have hRJ : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H ≤ J :=
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le H J
      (hcent.isSolvableRadicalCandidate hJ.torus.geometricallyConnected
        ((smoothCommHopfAlgProperty_iff _).mp hJ.torus.smooth))
  -- By conjugacy `S` lies in `T`, and so in the finite intersection of the radical and the derived
  -- group.
  let q := FiniteTypeCommHopfAlgCat.mkQuotient H D
  have hq := CommHopfAlgCat.mkQuotient_surjective H.obj D
  let S' := S.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom q) hq
  have hS' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H S') :=
    (torusCommHopfAlgProperty k).prop_of_iso
      (ObjectProperty.isoMk _ (q.hom.quotientIsoOfSurjective hq S)).symm hS.torus
  have hle : J ⊔ D ≤ S' := by
    refine sup_le ?_ (TauCeti.CommHopfAlgCat.le_comapOfSurjective_mkQuotient _)
    obtain ⟨S₁, hS₁, hS₁'⟩ := HopfIdeal.exists_isMaximalTorus_le H hS'
    obtain ⟨g, rfl⟩ := hJ.exists_conjugate_eq hS₁'
    exact (hcent.isNormal.le_conjugate g).trans hS₁
  have hfin : Module.Finite k (H ⧸ S'.toIdeal) :=
    have := hH.moduleFinite_quotient_solvableRadical_sup_derived
    Module.Finite.of_surjective
      (CommHopfAlgCat.quotientMapOfLe H.obj ((sup_le_sup_right hRJ D).trans hle)).hom.toLinearMap
      (CommHopfAlgCat.quotientMapOfLe_surjective H.obj _)
  have hS'triv : S' = HopfIdeal.augmentation k H :=
    have : Algebra.Smooth k (H ⧸ S'.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hS'.smooth
    have : IsReduced (H ⧸ S'.toIdeal) := isReduced_of_smooth k _
    have : ConnectedSpace (PrimeSpectrum (H ⧸ S'.toIdeal)) :=
      hS'.geometricallyConnected.connectedSpace
    (HopfIdeal.augmentation_quotient_eq_bot_iff S').mp
      HopfIdeal.augmentation_eq_bot_of_moduleFinite
  rwa [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _ hq,
    HopfIdeal.comapOfSurjective_augmentation]

/-- **A reductive group with a central maximal torus is that torus**, over an algebraically closed
field: if the maximal torus cut out by `J` is central, then `J = ⊥`. -/
theorem eq_bot_of_isMaximalTorus_of_isCentral (hH : reductiveCommHopfAlgProperty k H)
    {J : HopfIdeal k H.obj} (hJ : HopfIdeal.IsMaximalTorus k H.obj J) (hcent : J.IsCentral) :
    J = ⊥ := by
  have := hH.smooth
  have : IsReduced H := isReduced_of_smooth k _
  let D := CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj
  -- The derived group has trivial maximal tori, so it is unipotent, hence trivial.
  obtain ⟨S, hS⟩ := HopfIdeal.exists_isMaximalTorus (FiniteTypeCommHopfAlgCat.quotient H D)
  have hStriv := hH.eq_augmentation_of_isMaximalTorus_derived hJ hcent hS
  have hD := hH.derived
  have := hD.smooth
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H D) := isReduced_of_smooth k _
  have := hD.geometricallyConnected.connectedSpace
  have hu := HopfIdeal.IsMaximalTorus.unipotent (hStriv ▸ hS)
  have hDtriv : D = HopfIdeal.augmentation k H :=
    le_antisymm (HopfIdeal.le_augmentation k H D) <|
      hH.unipotentRadicalDefiningIdeal_eq_augmentation.ge.trans <|
        FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le H D
          (.mk (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj) hD.geometricallyConnected
            ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mpr
              ⟨hD.smooth, hu⟩))
  -- So the group is commutative and reductive: it is a torus.
  have := (CommHopfAlgCat.derivedDefiningIdeal_eq_augmentation_iff_isCocomm H.obj).mp hDtriv
  have hT := hH.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k H.obj)
  exact le_bot_iff.mp (((HopfIdeal.isMaximalTorus_iff ..).mp hJ).2 _
    ((torusCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.quotientBotIso H).symm hT) bot_le)

end reductiveCommHopfAlgProperty

namespace SplitMaximalTorus

variable {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The unipotent radical of the closed subgroup cut out by `I`, as a closed subgroup of the ambient
group, is unipotent, smooth and geometrically connected. -/
private theorem unipotent_smooth_connected_comapOfSurjective_unipotentRadical
    (I : HopfIdeal k H) :
    let J := (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective _ _)
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) ∧
      smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) ∧
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) := by
  intro J
  let C := FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I
  have hU := FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal C
  let e : CommHopfAlgCat.quotient H J ≅ CommHopfAlgCat.quotient C.obj _ :=
    (CommHopfAlgCat.mkQuotient H I).quotientIsoOfSurjective
      (CommHopfAlgCat.mkQuotient_surjective _ _)
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal C)
  exact ⟨(unipotentCommHopfAlgProperty k).prop_of_iso e.symm hU.unipotent,
    (smoothCommHopfAlgProperty k).prop_of_iso e.symm
      ((smoothCommHopfAlgProperty_iff _).mpr hU.smooth),
    (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e.symm hU.geometricallyConnected⟩

section IsAlgClosed

variable [IsAlgClosed k]

/-- Over an algebraically closed field, a connected unipotent subgroup of the centralizer of a
maximal torus `T`, normalized by the rational points of the normalizer of `T`, lies in every Borel
subgroup. -/
theorem le_of_isBorelOverAlgClosed_of_unipotent [IsReduced H] (T : SplitMaximalTorus k H r)
    {J : HopfIdeal k H} [IsReduced (CommHopfAlgCat.quotient H J)]
    [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient H J))]
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H J))
    (hcent : BialgHom.centralizerHopfIdeal T.coordinateMap.hom ≤ J)
    (hnorm : ∀ n ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective, J.conjugate n = J)
    {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B) : B ≤ J := by
  let G := FiniteTypeCommHopfAlgCat.of k H
  let f := (CommHopfAlgCat.mkQuotient H J).hom
  have hf (g : WithConv (H →ₐ[k] k)) : g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (.of k k) ↔
      ∃ u, BialgHom.mapDomain f u = g := by
    rw [← SetLike.mem_coe, ← CommHopfAlgCat.range_mapDomain_mkQuotient]
    rfl
  -- Chevalley's theorem supplies a line `[m]` with stabilizer `B`.
  obtain ⟨M, _, _, _, _, m, hm, -, hstab⟩ :=
    HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints_and_mem_iff (H := H) B
  -- Pass to the representation `N` generated by `m`.
  let N := Subcomodule.cyclic k H m
  let m' : N := ⟨m, Subcomodule.self_mem_cyclic m⟩
  have hm' : Module.IsUnimodular k m' := Module.isUnimodular_iff.mpr <|
    Module.Projective.exists_dual_eq_one k fun h ↦ hm.ne_zero (congrArg Subtype.val h)
  have hstabN (g : WithConv (H →ₐ[k] k)) :
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H B (.of k k) ↔
        (k ∙ m').map (Comodule.basePointsRepresentation N g) = k ∙ m' := by
    rw [hstab, ← Bialgebra.ofConv_one_eq_counitAlgHom,
      Comodule.projectiveOrbitMap_kernelPoint_eq_iff_span_eq, map_one, one_apply_eq_self,
      ← (Submodule.map_injective_of_injective N.subtype_injective).eq_iff]
    simp [Submodule.map_span, m']
  have : Algebra.Smooth k (CommHopfAlgCat.quotient H B) := (smoothCommHopfAlgProperty_iff _).mp
    ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.1.smooth
  have hred : IsReduced (CommHopfAlgCat.quotient H B) := isReduced_of_smooth k _
  have hclosed := hB.isClosed_range_projectiveOrbitMap hm' <|
    HopfIdeal.le_of_quotientPointsSubgroup_le (H := H) (K := k) fun g hg ↦
      ((k ∙ m').mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff g).mpr ((hstabN g).mp hg)
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_injOn_pairing
    (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot N T.coordinateMap.hom.toCoalgHom)
  refine HopfIdeal.le_of_quotientPointsSubgroup_le (H := H) (K := k) fun g hg ↦ ?_
  obtain ⟨u, rfl⟩ := (hf g).mp hg
  rw [hstabN, Comodule.basePointsRepresentation_mapDomain_eq_one_of_isClosed (H := G)
    (f := f) T.surjective (T.definingIdeal_eq_kerOfSurjective ▸ T.isMaximalTorus_definingIdeal)
    hψ hJ (fun u ↦ CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hcent _ ((hf _).mpr ⟨u, rfl⟩))
    (fun n hn u ↦ ?_) hm' hclosed (Subcomodule.cyclic_mk_self m) u]
  · exact Submodule.map_id _
  · have h := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff J n⁻¹ (BialgHom.mapDomain f u)).mpr
      ((hf _).mpr ⟨u, rfl⟩)
    rw [hnorm _ (inv_mem hn), inv_inv] at h
    exact (hf _).mp h

/-- The rational points of the normalizer of a maximal torus normalize its centralizer. -/
private theorem conjugate_centralizerHopfIdeal_eq_self (T : SplitMaximalTorus k H r)
    [IsReduced (CommHopfAlgCat.quotient H (BialgHom.centralizerHopfIdeal T.coordinateMap.hom))]
    {n : WithConv (H →ₐ[k] k)}
    (hn : n ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
    (BialgHom.centralizerHopfIdeal T.coordinateMap.hom).conjugate n =
      BialgHom.centralizerHopfIdeal T.coordinateMap.hom := by
  let I := BialgHom.centralizerHopfIdeal T.coordinateMap.hom
  have hle (n) (hn : n ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
      I.conjugate n ≤ I := by
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (H := H) (K := k) fun c hc ↦ ?_
    have hcN := BialgHom.mem_normalizerPoints_of_centralizerHopfIdeal_le_ker
      T.coordinateMap.hom T.surjective
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _).mp hc)
    -- The rational centralizer is normal in the rational normalizer.
    have h : n⁻¹ * c * n⁻¹⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k k) :=
      (BialgHom.normal_centralizerPointsSubgroup_subgroupOf_normalizerPoints
        T.coordinateMap.hom T.surjective).conj_mem ⟨c, hcN⟩ hc ⟨n⁻¹, inv_mem hn⟩
    have h' := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I n _).mpr h
    rwa [show n * (n⁻¹ * c * n⁻¹⁻¹) * n⁻¹ = c by group] at h'
  exact le_antisymm (hle n hn) <| by
    simpa using (HopfIdeal.conjugate_le_iff_le_conjugate_inv I I n⁻¹).mp (hle _ (inv_mem hn))

/-- **The centralizer of a maximal torus of a reductive group is reductive**, over an algebraically
closed field. -/
theorem reductive_quotient_centralizerHopfIdeal (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k H) (BialgHom.centralizerHopfIdeal T.coordinateMap.hom)) := by
  let G := FiniteTypeCommHopfAlgCat.of k H
  have : Algebra.Smooth k H := hH.smooth
  have : IsReduced H := isReduced_of_smooth k _
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  let I := BialgHom.centralizerHopfIdeal T.coordinateMap.hom
  let C := FiniteTypeCommHopfAlgCat.quotient G I
  have hsm : Algebra.Smooth k C := (smoothCommHopfAlgProperty_iff _).mp <|
    BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal (H := G) T.coordinateMap.hom
  have : IsReduced (CommHopfAlgCat.quotient H I) := isReduced_of_smooth k C
  refine (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k _).mpr
    ⟨hsm,
      BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_centralizerHopfIdeal _, ?_⟩
  -- View the unipotent radical `U` of the centralizer as a closed subgroup of `G`.
  let F (I : HopfIdeal k H) : HopfIdeal k H :=
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient G I)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective _ _)
  let J := F I
  obtain ⟨hJ, hJs, hJc⟩ := unipotent_smooth_connected_comapOfSurjective_unipotentRadical (H := H) I
  replace hJs : Algebra.Smooth k (CommHopfAlgCat.quotient H J) :=
    (smoothCommHopfAlgProperty_iff _).mp hJs
  have : IsReduced (CommHopfAlgCat.quotient H J) := isReduced_of_smooth k _
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient H J)) := hJc.connectedSpace
  have hnorm (n) (hn : n ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
      J.conjugate n = J := by
    refine (HopfIdeal.conjugate_comapOfSurjective_unipotentRadicalDefiningIdeal (H := G) I n).trans
      (congrArg F (T.conjugate_centralizerHopfIdeal_eq_self hn))
  -- `U` lies in every Borel subgroup, hence in the solvable radical, which is a torus.
  have hR : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G ≤ J :=
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le_of_forall_isBorelOverAlgClosed G hJc
      fun B hB ↦ T.le_of_isBorelOverAlgClosed_of_unipotent hJ
        (TauCeti.CommHopfAlgCat.le_comapOfSurjective_mkQuotient _) hnorm hB
  have hsup := FiniteTypeCommHopfAlgCat.sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent
    G ((torusCommHopfAlgProperty.split k _ hH.torus_solvableRadical).groupLikeSpanned k _)
    (U := J) ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mpr ⟨hJs, hJ⟩)
  rw [sup_eq_right.mpr hR] at hsup
  rwa [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _
    (CommHopfAlgCat.mkQuotient_surjective H I), HopfIdeal.comapOfSurjective_augmentation]

/-- The centralizer of a maximal torus over an algebraically closed field is the torus. -/
private theorem centralizerHopfIdeal_eq_definingIdeal_of_isAlgClosed (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    BialgHom.centralizerHopfIdeal T.coordinateMap.hom = T.definingIdeal := by
  let G := FiniteTypeCommHopfAlgCat.of k H
  let I := BialgHom.centralizerHopfIdeal T.coordinateMap.hom
  let q := FiniteTypeCommHopfAlgCat.mkQuotient G I
  have hq := CommHopfAlgCat.mkQuotient_surjective H I
  -- `J` cuts out `T` inside its centralizer.
  let p := BialgHom.toCentralizer T.coordinateMap.hom
  have hcomp (x : H) : p ((CommHopfAlgCat.mkQuotient H I).hom x) = T.coordinateMap.hom x :=
    BialgHom.toCentralizer_mk T.coordinateMap.hom x
  have hp : Function.Surjective p := fun y ↦
    let ⟨x, hx⟩ := T.surjective y
    ⟨_, (hcomp x).trans hx⟩
  let J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient G I) := HopfIdeal.kerOfSurjective p hp
  have hcomap : J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom q) hq =
      T.definingIdeal := by
    ext x
    rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective, T.mem_definingIdeal]
    exact (congrArg (· = 0) (hcomp x)).to_iff
  have hJ : HopfIdeal.IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient G I).obj J :=
    .of_comapOfSurjective q hq (hcomap ▸ T.isMaximalTorus_definingIdeal)
  have hcent : J.IsCentral := (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral p hp).mp
    ((BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint p).mpr
      (BialgHom.isCentralPoint_toCentralizer _))
  rw [← hcomap, (T.reductive_quotient_centralizerHopfIdeal hH).eq_bot_of_isMaximalTorus_of_isCentral
    hJ hcent, HopfIdeal.comapOfSurjective_bot]
  exact (HopfIdeal.kerOfSurjective_mkBialgHom I).symm

end IsAlgClosed

/-- **The centralizer of a split maximal torus of a reductive group is the torus**, over any field
and as an equality of closed subgroup schemes: `C_G(T) = T`. -/
theorem centralizerHopfIdeal_eq_definingIdeal (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    BialgHom.centralizerHopfIdeal T.coordinateMap.hom = T.definingIdeal := by
  let K := AlgebraicClosure k
  have : Algebra.Smooth k H := hH.smooth
  have hsm := (smoothCommHopfAlgProperty_iff _).mp <|
    BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of k H) T.coordinateMap.hom
  have : IsReduced
      (CommHopfAlgCat.quotient H (BialgHom.centralizerHopfIdeal T.coordinateMap.hom)) :=
    isReduced_of_smooth k _
  refine le_antisymm (T.definingIdeal_eq_kerOfSurjective ▸
    BialgHom.centralizerHopfIdeal_le_kerOfSurjective _ T.surjective) ?_
  -- It suffices to compare points over the algebraic closure `K`, where `C_{G_K}(T_K) = T_K`.
  refine HopfIdeal.le_of_quotientPointsSubgroup_le (H := H) (K := K) fun g hg ↦ ?_
  have hT : (T.baseChange K).coordinateMap.hom =
      T.coordinateMap.hom.monoidAlgebraBaseChange K := by
    refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact congrArg (s • ·) ((T.baseChange_coordinateMap_hom_one_tmul K x).trans
      ((T.coordinateMap.hom.monoidAlgebraBaseChange_tmul K 1 x).trans (one_smul _ _)).symm)
  have hg' := (BialgHom.mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq
    T.coordinateMap.hom g).mp hg
  rw [← hT] at hg'
  have hle := (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq
    (T.baseChange K).coordinateMap.hom (AlgHom.baseChangePointsMulEquiv (K := K) g)).mpr
      (AlgHom.ext fun x ↦ by
        rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
        exact DFunLike.congr_fun hg' x)
  rw [(T.baseChange K).centralizerHopfIdeal_eq_definingIdeal_of_isAlgClosed
    (hH.baseChange (K := K))] at hle
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  have hx' : (1 : K) ⊗ₜ[k] x ∈ (T.baseChange K).definingIdeal := by
    rw [mem_definingIdeal, baseChange_coordinateMap_hom_one_tmul, (T.mem_definingIdeal x).mp hx,
      map_zero]
  simpa using RingHom.mem_ker.mp (hle hx')

end SplitMaximalTorus

end TauCeti
