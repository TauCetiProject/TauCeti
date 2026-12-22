/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.CompleteQuotient
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Reductive.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Torus
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Solvability
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Kernel
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Reduced
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Solvable
import TauCeti.Topology.KrullDimension.Irreducible
import Mathlib.Algebra.CharZero.Infinite

/-!
# Flag varieties and Weyl groups of semisimple rank one

Let `G` be a reductive group over an algebraically closed field `k` of characteristic zero, `T` a
split maximal torus and `B` a Borel subgroup. If `G` is not a torus, then its Weyl group is
nontrivial. If the Weyl group has exactly two elements, then the flag variety `G/B` is the
projective line.

The quotient `G/B` is a closed orbit `Z` of `G` in the projective space of a representation. Two
facts bound its dimension.

* The torus `T` has at least `dim Z + 1` fixed points on `Z`
  (`IsClosed.add_one_le_encard_fixed_of_le_topologicalKrullDim`) and at most as many as the Weyl
  group has elements (`TauCeti.HopfIdeal.IsMaximalTorus.encard_fixed_range_projectiveOrbitMap_le`),
  because `T` is its own centralizer.
* If `G` is not a torus, its Lie algebra contains an `sl₂` triple, which integrates to a morphism
  `SL₂ ⟶ G` with central kernel. The group `SL₂(k)` is not solvable, so it fixes no point of `Z`,
  since the stabilizers are conjugates of the solvable group `B(k)`. A closed orbit of `SL₂` in `Z`
  therefore has positive dimension.

So the Weyl group has at least two elements. If it has two, then `Z` has dimension one and is a
closed orbit of `SL₂`, that is, a projective line.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.nontrivial_weylGroup`: the Weyl group of a reductive group
  that is not a torus is nontrivial.
* `TauCeti.reductiveCommHopfAlgProperty.nonempty_fppfHomogeneousQuotient_iso_projectiveLine`: if the
  Weyl group has order two, then `G/B` is the projective line.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 20 and Theorem 21.11.
* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemmas 21.41 and 21.42.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A subgroup with a conjugate inside a solvable subgroup is solvable. -/
private theorem isSolvable_of_forall_conj_mem {G : Type*} [Group G] {K S : Subgroup G}
    [Group.IsSolvable S] (g : G) (h : ∀ x ∈ K, g⁻¹ * x * g ∈ S) : Group.IsSolvable K := by
  let ψ : K →* S := ((MulAut.conj g⁻¹).toMonoidHom.comp K.subtype).codRestrict S
    fun x ↦ by simpa using h x x.property
  exact Group.isSolvable_of_isSolvable_injective (f := ψ) fun x y hxy ↦
    Subtype.ext ((MulAut.conj g⁻¹).injective (congrArg Subtype.val hxy))

omit [IsAlgClosed k] in
/-- The image of `SL₂(k)` in `G(k)` under the morphism of an `sl₂` triple is not solvable. -/
private theorem not_isSolvable_range_mapDomain_sl2CoordinateMap
    {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)} (t : IsSl2Triple h e f) :
    ¬ Group.IsSolvable (BialgHom.mapDomain (A := k) t.sl2CoordinateMap.hom).range := by
  intro hsolv
  let φ := BialgHom.mapDomain (A := k) t.sl2CoordinateMap.hom
  -- The kernel is central, so `SL₂(k)` itself would be solvable.
  have hker : φ.rangeRestrict.ker ≤ (Subgroup.center _).subtype.range := by
    intro g hg
    rw [Subgroup.range_subtype]
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hg
    refine HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr
      (CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup _ _
        t.isCentral_kernelHopfIdeal_sl2CoordinateMap (CommAlgCat.of k k)
        ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦ ?_)))
    refine (CommHopfAlgCat.kernelHopfIdeal_toIdeal_le_ker_iff t.sl2CoordinateMap g.ofConv).mpr
      ?_ hx
    rw [BialgHom.mapDomain_apply] at hg
    exact congrArg WithConv.ofConv hg
  have : Group.IsSolvable φ.range := hsolv
  have := Group.isSolvable_of_ker_le_range _ _ hker
  exact Matrix.SpecialLinearGroup.not_isSolvable_fin_two_of_infinite k
    (Group.isSolvable_of_isSolvable_injective
      (f := (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm.toMonoidHom)
      (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm.injective)

/-- **`SL₂` has a closed orbit on `G/B` that is not a point.** Let `Z` be the orbit of the line
`k ∙ m`, where the stabilizer of the line has the rational points of a Borel subgroup `B`, and
suppose that `Z` is closed. Then the morphism `SL₂ ⟶ G` of an `sl₂` triple has a closed orbit
in `Z` on whose points it does not act trivially. -/
private theorem exists_isClosed_sl2_orbit_subset
    {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)} (t : IsSl2Triple h e f)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hstab : ∀ a : WithConv (H →ₐ[k] k),
      a ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) ↔
        Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint a.ofConv) =
          Comodule.projectiveOrbitMap (H := H) m hm
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)))
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    letI : Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M :=
      Comodule.Corestrict t.sl2CoordinateMap.hom.toCoalgHom
    ∃ (m' : M) (hm' : Module.IsUnimodular k m'),
      IsClosed (Set.range (Comodule.projectiveOrbitMap
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm')) ∧
      Set.range (Comodule.projectiveOrbitMap
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm') ⊆
          Set.range (Comodule.projectiveOrbitMap (H := H) m hm) ∧
      (k ∙ m').stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) ≠ ⊥ := by
  let φ := BialgHom.mapDomain (A := k) t.sl2CoordinateMap.hom
  let : Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M :=
    Comodule.Corestrict t.sl2CoordinateMap.hom.toCoalgHom
  have hinv (g : WithConv (H →ₐ[k] k)) : Set.MapsTo (Comodule.projectivePointTranslation g).hom
      (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))
      (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)) :=
    Set.mapsTo_iff_image_subset.mpr
      (Comodule.image_projectivePointTranslation_range_projectiveOrbitMap g m hm).le
  obtain ⟨m', hm', hclosed', hsub⟩ :=
    Comodule.exists_isClosed_range_projectiveOrbitMap_subset_of_isClosed
      (H := SpecialLinear.coordinateHopfAlgebra k 2) hclosed
      ⟨_, AlgHom.kernelPoint (Bialgebra.counitAlgHom k H), rfl⟩ fun s ↦ by
        rw [BialgHom.projectivePointTranslation_corestrict]
        exact hinv _
  refine ⟨m', hm', hclosed', hsub, fun hbot ↦
    not_isSolvable_range_mapDomain_sl2CoordinateMap t ?_⟩
  -- Otherwise `SL₂(k)` fixes the point `g • [m]` of `Z` for some `g`.
  obtain ⟨g, hg⟩ := (Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints
    m hm).ge ⟨hsub ⟨AlgHom.kernelPoint (Bialgebra.counitAlgHom k _), rfl⟩,
      Comodule.projectiveOrbitMap_kernelPoint_mem_closedPoints m' hm' _⟩
  dsimp only at hg
  have hmem (s) : g⁻¹ * φ s * g ∈
      CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
    have hs := (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff
      (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm' s).mp (by
        rw [hbot, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
        intro x hx
        rw [HopfIdeal.mem_bot.mp hx, map_zero])
    have hs' := Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint
      (H := SpecialLinear.coordinateHopfAlgebra k 2) s 1 m' hm'
    rw [mul_one, hs, BialgHom.projectivePointTranslation_corestrict] at hs'
    -- `1` is the counit by definition of the convolution product.
    have hone : (1 : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)).ofConv =
      Bialgebra.counitAlgHom k _ := rfl
    rw [hone, ← hg, Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
      eq_comm, Comodule.projectiveOrbitMap_kernelPoint_eq_iff, ← hstab, ← mul_assoc] at hs'
    exact hs'
  -- so `g⁻¹ SL₂(k) g` lies in the solvable group `B(k)`.
  have hBsolv : Group.IsSolvable
      (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)) := by
    have hBprop := ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop
    have := hBprop.geometricallySolvable.isSolvable
    exact Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  exact isSolvable_of_forall_conj_mem g (by rintro _ ⟨s, rfl⟩; exact hmem s)

omit [CharZero k] in
/-- An orbit of a reduced connected group in projective space whose line is not stable under the
group has positive dimension. -/
private theorem one_le_topologicalKrullDim_range_projectiveOrbitMap
    {K M : Type u} [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K] [IsReduced K]
    [IrreducibleSpace (PrimeSpectrum K)] [AddCommGroup M] [Module k M] [Comodule k K M]
    [Module.Finite k M] (m : M) (hm : Module.IsUnimodular k m)
    (hstab : (k ∙ m).stabilizerHopfIdeal K ≠ ⊥) :
    1 ≤ topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := K) m hm)) := by
  obtain ⟨n, hn⟩ :=
    Comodule.exists_topologicalKrullDim_range_projectiveOrbitMap_eq_natCast (H := K) m hm
  rw [hn]
  refine Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hstab ?_)
  have := Subtype.irreducibleSpace
    (Comodule.isIrreducible_range_projectiveOrbitMap (H := K) m hm)
  have hsub := topologicalKrullDim_eq_zero_iff_subsingleton.mp (hn.trans (by rw [h0]; rfl))
  have := (CommHopfAlgCat.isReduced_quotient_bot_iff (_root_.CommHopfAlgCat.of k K)).mpr
    inferInstance
  -- The orbit is a point, so every rational point stabilizes the line.
  refine le_bot_iff.mp (HopfIdeal.le_of_quotientPointsSubgroup_le (K := k)
    (H := _root_.CommHopfAlgCat.of k K) fun p _ ↦ ?_)
  exact (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm p).mpr
    (congrArg Subtype.val (hsub.elim ⟨_, _, rfl⟩ ⟨_, _, rfl⟩))

/-- The dimension of a closed orbit of a reductive group in projective space is less than the
number of elements of the Weyl group. -/
private theorem topologicalKrullDim_range_projectiveOrbitMap_add_one_le
    (hH : reductiveCommHopfAlgProperty k H) {r : ℕ} (T : SplitMaximalTorus k H.obj r)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)))
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    d + 1 ≤ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
  let : Comodule k (MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r)))) M :=
    Comodule.Corestrict T.coordinateMap.hom.toCoalgHom
  have h := hclosed.add_one_le_encard_fixed_of_le_topologicalKrullDim
    (X := SplitTorus.characterGroup (ULift.{u} (Fin r))) (fun t ↦ by
      rw [BialgHom.projectivePointTranslation_corestrict, Set.mapsTo_iff_image_subset]
      exact (Comodule.image_projectivePointTranslation_range_projectiveOrbitMap _ m hm).le) d hd
  simp only [BialgHom.projectivePointTranslation_corestrict] at h
  have hT : HopfIdeal.IsMaximalTorus k H.obj
      (HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective) :=
    T.definingIdeal_def ▸ HopfIdeal.isMaximalTorus_of_baseChange _ _ (Iso.refl _)
      (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient) (HopfIdeal.map_id _)
      (T.isMaximalTorus_geometricFiber k)
  have hcard := h.trans (hT.encard_fixed_range_projectiveOrbitMap_le (by
    rw [T.centralizerHopfIdeal_eq_definingIdeal hH, T.definingIdeal_def]) m hm)
  rw [ENat.card_eq_coe_natCard] at hcard
  exact_mod_cast hcard

/-- **The projective line in `G/B`.** Let `G` be a reductive group that is not a torus, `T` a
split maximal torus, and `Z` a closed orbit in projective space of a line whose stabilizer has the
rational points of a Borel subgroup. The Weyl group of `T` has at least two elements, and if it has
no more, then `Z` is an orbit of `SL₂` and a projective line. -/
private theorem two_le_card_weylGroup_and_nonempty_iso_projectiveLine
    (hH : reductiveCommHopfAlgProperty k H) (htorus : ¬ torusCommHopfAlgProperty k H)
    {r : ℕ} (T : SplitMaximalTorus k H.obj r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hstab : ∀ a : WithConv (H →ₐ[k] k),
      a ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) ↔
        Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint a.ofConv) =
          Comodule.projectiveOrbitMap (H := H) m hm
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)))
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    2 ≤ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ∧
      (Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ≤ 2 →
        Nonempty (Over.mk (Comodule.projectiveOrbitToSpec (H := H) m hm) ≅
          Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))))) := by
  have := hH.smooth
  have := hH.geometricallyConnected.irreducibleSpace
  have := (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k
    2).irreducibleSpace
  have := isReduced_of_smooth k H
  obtain ⟨h, e, f, t⟩ := hH.exists_isSl2Triple htorus
  let : Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M :=
    Comodule.Corestrict t.sl2CoordinateMap.hom.toCoalgHom
  obtain ⟨m', hm', hclosed', hsub, hne⟩ :=
    exists_isClosed_sl2_orbit_subset t hB m hm hstab hclosed
  have hone := one_le_topologicalKrullDim_range_projectiveOrbitMap
    (K := SpecialLinear.coordinateHopfAlgebra k 2) m' hm' hne
  refine ⟨topologicalKrullDim_range_projectiveOrbitMap_add_one_le hH T m hm hclosed 1
    (hone.trans (Topology.IsInducing.topologicalKrullDim_le
      (Topology.IsEmbedding.inclusion hsub).isInducing)), fun hcard ↦ ?_⟩
  -- Both orbits have dimension one, so they are equal.
  have hrange : Set.range (Comodule.projectiveOrbitMap
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm') =
      Set.range (Comodule.projectiveOrbitMap (H := H) m hm) := by
    by_contra hneq
    obtain ⟨n, hn⟩ := Comodule.exists_topologicalKrullDim_range_projectiveOrbitMap_eq_natCast
      (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm'
    rw [hn] at hone
    have hle := (Comodule.isIrreducible_range_projectiveOrbitMap (H := H) m hm)
      |>.topologicalKrullDim_add_one_le hclosed' (hsub.ssubset_of_ne hneq)
    rw [hn] at hle
    have := topologicalKrullDim_range_projectiveOrbitMap_add_one_le hH T m hm hclosed (n + 1)
      (by exact_mod_cast hle)
    have : 1 ≤ n := by exact_mod_cast hone
    omega
  obtain ⟨i⟩ := SpecialLinear.Borel.nonempty_projectiveOrbitScheme_iso_projectiveLine_of_isClosed
    m' hm' hclosed' hne
  have := (Comodule.isClosedImmersion_projectiveOrbitι_iff_isClosed (H := H) m hm).mpr hclosed
  have := (Comodule.isClosedImmersion_projectiveOrbitι_iff_isClosed
    (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm').mpr hclosed'
  let j := IsClosedImmersion.isoOfRangeEq (Comodule.projectiveOrbitι (H := H) m hm)
    (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm')
    (by rw [Comodule.range_projectiveOrbitι, Comodule.range_projectiveOrbitι, hrange])
  refine ⟨Over.isoMk (g := Over.mk (Comodule.projectiveOrbitToSpec
    (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm')) j ?_ ≪≫ i⟩
  simp [Comodule.projectiveOrbitToSpec_def, j]

/-- Let `G` be a reductive group that is not a torus and `B` a Borel subgroup. The Weyl group has at
least two elements, and if it has no more, then `G/B` is the projective line. -/
private theorem two_le_card_weylGroup_and_nonempty_fppfHomogeneousQuotient_iso
    (hH : reductiveCommHopfAlgProperty k H) (htorus : ¬ torusCommHopfAlgProperty k H)
    {r : ℕ} (T : SplitMaximalTorus k H.obj r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B) :
    2 ≤ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ∧
      (Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ≤ 2 →
        Nonempty (CommHopfAlgCat.fppfHomogeneousQuotient H.obj B ≅ CommAlgCat.pointsSheaf
          (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))))) := by
  have := hH.smooth
  have := isReduced_of_smooth k H
  obtain ⟨M, _, _, _, _, m, hm, ⟨E⟩, hstab⟩ :=
    HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints_and_mem_iff B
  have hproper : IsProper (Comodule.projectiveOrbitToSpec (H := H) m hm) := hB.isProper_hom E
  obtain ⟨h2, hiso⟩ := two_le_card_weylGroup_and_nonempty_iso_projectiveLine hH htorus T hB m hm
    hstab (Comodule.isClosed_range_projectiveOrbitMap_of_isProper m hm)
  exact ⟨h2, fun h ↦ (hiso h).map fun i ↦ E ≪≫ (CommAlgCat.pointsSheafFunctor k).mapIso i⟩

namespace reductiveCommHopfAlgProperty

variable {r : ℕ}

/-- **The Weyl group of a reductive group that is not a torus is nontrivial**, for every split
maximal torus `T`. -/
theorem nontrivial_weylGroup (hH : reductiveCommHopfAlgProperty k H)
    (htorus : ¬ torusCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r) :
    Nontrivial (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
  obtain ⟨B, hB⟩ := HopfIdeal.exists_minimal_isBorelCandidate H
  exact Finite.one_lt_card_iff_nontrivial.mp
    (two_le_card_weylGroup_and_nonempty_fppfHomogeneousQuotient_iso hH htorus T
      ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩)).1

/-- **The flag variety of a reductive group of semisimple rank one is the projective line.** Let `G`
be a reductive group whose Weyl group, for some split maximal torus, has order two. For every Borel
subgroup `B`, the fppf homogeneous quotient `G/B` is represented by the projective line `ℙ(k²)` of
lines in `k²`. -/
theorem nonempty_fppfHomogeneousQuotient_iso_projectiveLine
    (hH : reductiveCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r)
    (hW : Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) = 2)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B) :
    Nonempty (CommHopfAlgCat.fppfHomogeneousQuotient H.obj B ≅ CommAlgCat.pointsSheaf
      (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))))) := by
  refine (two_le_card_weylGroup_and_nonempty_fppfHomogeneousQuotient_iso hH (fun htorus ↦ ?_)
    T hB).2 hW.le
  have : Coalgebra.IsCocomm k H := htorus.isCocomm
  rw [BialgHom.weylGroup_eq_bot_of_isCocomm, Subgroup.card_bot] at hW
  exact absurd hW (by decide)

end reductiveCommHopfAlgProperty

end TauCeti
