/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Pole.Relation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Independence
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# A weight-six equation for a genus-one family over a Noetherian local ring

Lift the canonical section `z` of the marked point on the closed fibre. Choose `x` and `y` of
weights two and three nonvanishing there. The different vanishing orders give six independent
monomials of weight six on the fibre, hence a basis by Riemann–Roch.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

private theorem finrank_pullback_poleSections {S X : Scheme.{u}} {π : X ⟶ S}
    [IsSeparated π] [SmoothOfRelativeDimension 1 π] {s : S ⟶ X} (hs : s ≫ π = 𝟙 _)
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [ConnectedSpace Y]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1)
    (n : ℕ) (hn : 0 < n) :
    Module.finrank k (Cohomology ((Scheme.Modules.pullback g).obj
      (tensorPow (sectionDivisorLineBundle hs 1).obj n)) 0) = n := by
  obtain ⟨e⟩ := nonempty_iso_sectionDivisorLineBundle_tensorPow hs n
  exact (cohomologyBaseLinearEquivOfIso k
    ((Scheme.Modules.pullback g).mapIso e) 0).finrank_eq.symm.trans
    (subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one
      hs n hn k hg H).2

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hg : ∀ p, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1 p = 1)

include hg

/-- On a genus-one family over a Noetherian local ring, weighted sections `z,x,y` can be
chosen so that their six pole monomials reduce to a basis and the square of `y` has a
unique expansion in them over the base ring. The zero locus of `z` on the closed fibre is
exactly its marked point, where `x,y` are nonvanishing. -/
theorem exists_weierstrass_pole_sections
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    let L := sectionDivisorLineBundle hs 1
    let M := tensorPow L.obj 6
    let p := s (IsLocalRing.closedPoint R)
    ∃ (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤)),
      g ⁻¹ᵁ L.obj.nonvanishingLocus z = g ⁻¹ᵁ s.ker.support.compl ∧
      p ∈ (tensorPow L.obj 2).nonvanishingLocus x ∧ p ∈ (tensorPow L.obj 3).nonvanishingLocus y ∧
      (∃ b : Basis (Fin 6) (IsLocalRing.ResidueField R)
        (Cohomology ((Scheme.Modules.pullback g).obj M) 0),
        ∀ i, b i = g.cohomologyPullback M 0
          ((cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i))) ∧
      ∃! c : Fin 6 → R, mulTensorPowSections y y = ∑ i,
        baseRingToGlobalSections R X (c i) • weierstrassPoleMonomials z x y i := by
  let k := IsLocalRing.ResidueField R
  let L := sectionDivisorLineBundle hs 1
  let M := tensorPow L.obj 6
  let p := s (IsLocalRing.closedPoint R)
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨p', hp⟩ : p ∈ Set.range g :=
    (range_fst_of_isPullback_residue H).ge (section_apply hs _)
  obtain ⟨z', hz', -, hD'⟩ :=
    exists_ne_zero_and_zeroIdealSheaf_pullback_sectionDivisorLineBundle_eq_comap_ker
      hs H
  obtain ⟨z, hz⟩ :=
    surjective_pullbackSections_sectionDivisorLineBundle hs hg 1 (by decide)
      (IsLocalRing.residue_surjective : Function.Surjective (algebraMap R k)) H z'
  have hD : g ⁻¹ᵁ L.obj.nonvanishingLocus z = g ⁻¹ᵁ s.ker.support.compl :=
    (g.nonvanishingLocus_pullbackSections z).symm.trans ((congrArg _ hz).trans hD')
  have hgpz : g p' ∉ L.obj.nonvanishingLocus z := by
    intro h
    have h' : p' ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus z := h
    rw [hD] at h'
    exact h' (hp.symm ▸ s.range_subset_ker_support ⟨_, rfl⟩)
  have hgen (n : ℕ) (hn : 2 ≤ n) : (L.objTensorPow n).IsGloballyGenerated := by
    obtain ⟨e⟩ := nonempty_iso_sectionDivisorLineBundle_tensorPow hs n
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp
      (isGloballyGenerated_sectionDivisorLineBundle hs hg n hn)
  obtain ⟨x, hx⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hgen 2 (by decide))) p
  obtain ⟨y, hy⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hgen 3 (by decide))) p
  let v (i : Fin 6) := g.cohomologyPullback M 0
    ((cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i))
  have hlin : LinearIndependent k v := linearIndependent_pullback_weierstrassPoleMonomials
    (k := k) g L p' z x y (hz.trans_ne hz') hgpz (hp.symm ▸ hx) (hp.symm ▸ hy)
  have hdim := finrank_pullback_poleSections hs H
    ((H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1 default).trans (hg _)) 6 (by decide)
  have hcard : Fintype.card (Fin 6) =
      Module.finrank k (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    (Fintype.card_fin 6).trans hdim.symm
  let b := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hb (i : Fin 6) : b i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard) i
  exact ⟨z, x, y, hD, hx, hy, ⟨b, hb⟩,
    existsUnique_weierstrassPoleRelation hs hg H z x y b (fun i ↦ (hb i).symm)⟩

end TauCeti.AlgebraicGeometry
