/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Pole.Relation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Independence
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# A weight-six equation for the subgroup quotient over a local ring

Lift the canonical section `z` of the origin on the closed fibre. Choose `x` and `y` of weights
two and three nonvanishing at its zero. The different vanishing orders give six independent
monomials of weight six on the fibre, hence a basis by Riemann–Roch.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

private theorem finrank_pullback_poleSections {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {g : Y ⟶ Q.carrier} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) Q.structureMap t) (n : ℕ) (hn : 0 < n) :
    Module.finrank k (Cohomology ((Scheme.Modules.pullback g).obj
      (tensorPow (Q.zeroDivisorLineBundle 1).obj n)) 0) = n := by
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of k))
  obtain ⟨e⟩ := Q.nonempty_iso_zeroDivisorLineBundle_tensorPow n
  exact (cohomologyBaseLinearEquivOfIso k
    ((Scheme.Modules.pullback g).mapIso e) 0).finrank_eq.symm.trans
    (subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one
      Q.zero_structureMap n hn k (Q.finrank_cohomology_one_trivial_eq_one_of_isPullback H) H).2

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {E : EllipticCurveGeom (Spec (.of R))} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I) [IsNoetherianRing R]

/-- On the subgroup quotient over a local ring, weighted sections `z,x,y` can be
chosen so that their six pole monomials reduce to a basis and the square of `y` has a
unique expansion in them over the base ring. The zero locus of `z` on the closed fibre is
exactly its marked point, where `x,y` are nonvanishing. -/
theorem exists_weierstrass_pole_sections
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ Q.carrier}
    (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) Q.structureMap
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    letI : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
    let L := Q.zeroDivisorLineBundle 1
    let M := tensorPow L.obj 6
    let p := Q.zero (IsLocalRing.closedPoint R)
    ∃ (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤)),
      g ⁻¹ᵁ L.obj.nonvanishingLocus z = g ⁻¹ᵁ Q.zero.ker.support.compl ∧
      p ∈ (tensorPow L.obj 2).nonvanishingLocus x ∧ p ∈ (tensorPow L.obj 3).nonvanishingLocus y ∧
      (∃ b : Basis (Fin 6) (IsLocalRing.ResidueField R)
        (Cohomology ((Scheme.Modules.pullback g).obj M) 0),
        ∀ i, b i = g.cohomologyPullback M 0
          ((cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i))) ∧
      ∃! c : Fin 6 → R, mulTensorPowSections y y = ∑ i,
        baseRingToGlobalSections R Q.carrier (c i) • weierstrassPoleMonomials z x y i := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  let k := IsLocalRing.ResidueField R
  let L := Q.zeroDivisorLineBundle 1
  let M := tensorPow L.obj 6
  let p := Q.zero (IsLocalRing.closedPoint R)
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨p', hp⟩ : p ∈ Set.range g := by
    rw [Scheme.Pullback.range_fst_of_isPullback H]
    exact ⟨IsLocalRing.closedPoint k, (IsLocalRing.comap_closedPoint (IsLocalRing.residue R)).trans
      (congrArg (fun f : Spec (.of R) ⟶ _ ↦ f (IsLocalRing.closedPoint R))
        Q.zero_structureMap).symm⟩
  obtain ⟨z', hz', -, hD'⟩ :=
    exists_ne_zero_and_zeroIdealSheaf_pullback_sectionDivisorLineBundle_eq_comap_ker
      Q.zero_structureMap H
  obtain ⟨z, hz⟩ := Q.surjective_pullbackSections_zeroDivisorLineBundle 1 (by decide)
    (IsLocalRing.residue_surjective : Function.Surjective (algebraMap R k)) H z'
  have hD : g ⁻¹ᵁ L.obj.nonvanishingLocus z = g ⁻¹ᵁ Q.zero.ker.support.compl :=
    (g.nonvanishingLocus_pullbackSections z).symm.trans ((congrArg _ hz).trans hD')
  have hgpz : g p' ∉ L.obj.nonvanishingLocus z := by
    intro h
    have h' : p' ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus z := h
    rw [hD] at h'
    exact h' (hp.symm ▸ Q.zero.range_subset_ker_support ⟨_, rfl⟩)
  have hgen (n : ℕ) (hn : 2 ≤ n) : (L.objTensorPow n).IsGloballyGenerated := by
    obtain ⟨e⟩ := Q.nonempty_iso_zeroDivisorLineBundle_tensorPow n
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp
      (Q.isGloballyGenerated_zeroDivisorLineBundle n hn)
  obtain ⟨x, hx⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hgen 2 (by decide))) p
  obtain ⟨y, hy⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hgen 3 (by decide))) p
  let v (i : Fin 6) := g.cohomologyPullback M 0
    ((cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i))
  have hlin : LinearIndependent k v := linearIndependent_pullback_weierstrassPoleMonomials
    (k := k) g L p' z x y (hz.trans_ne hz') hgpz (hp.symm ▸ hx) (hp.symm ▸ hy)
  have hdim := Q.finrank_pullback_poleSections H 6 (by decide)
  have hcard : Fintype.card (Fin 6) =
      Module.finrank k (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    (Fintype.card_fin 6).trans hdim.symm
  let b := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hb (i : Fin 6) : b i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard) i
  exact ⟨z, x, y, hD, hx, hy, ⟨b, hb⟩,
    Q.exists_weighted_pole_relation H z x y b (fun i ↦ (hb i).symm)⟩

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
