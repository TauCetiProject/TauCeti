/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Pole.Relation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Independence
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral

/-!
# A weight-six equation for a genus-one family over a Noetherian local ring

Lift the canonical section `z` of the marked point on the closed fibre. Choose `x` and `y` of
weights two and three nonvanishing there. The different vanishing orders give six independent
monomials of weight six on the fibre, hence a basis by Riemann–Roch. These same monomials
form a basis over the local ring.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hg : fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1
    (IsLocalRing.closedPoint R) = 1)

include hg

/-- On a genus-one family over a Noetherian local ring, weighted sections `z,x,y` can be
chosen so that their six pole monomials form a basis over the local ring and on the
closed fibre. The square of `y` has a unique expansion in them over the base ring. On the
closed fibre, `z` vanishes precisely at the marked point, where `x,y` are nonvanishing. -/
theorem exists_weierstrassPole_sections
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
      (∃ b : Basis (Fin 6) R (Cohomology M 0),
        ∀ i, b i = (cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i)) ∧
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
  have hclosed (q : PrimeSpectrum R) (hq : q.asIdeal.IsMaximal) :
      fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1 q = 1 := by
    have he : q = IsLocalRing.closedPoint R := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hq)
    rwa [he]
  obtain ⟨z, hz⟩ :=
    surjective_pullbackSections_sectionDivisorLineBundle_of_genus_eq_one hs hclosed 1 (by decide)
      (IsLocalRing.residue_surjective : Function.Surjective (algebraMap R k)) H z'
  have hD : g ⁻¹ᵁ L.obj.nonvanishingLocus z = g ⁻¹ᵁ s.ker.support.compl :=
    (g.nonvanishingLocus_pullbackSections z).symm.trans ((congrArg _ hz).trans hD')
  have hgpz : g p' ∉ L.obj.nonvanishingLocus z := by
    intro h
    rw [← Scheme.Hom.mem_preimage, hD] at h
    exact h (hp.symm ▸ s.range_subset_ker_support ⟨_, rfl⟩)
  have hgen (n : ℕ) (hn : 2 ≤ n) : (L.objTensorPow n).IsGloballyGenerated := by
    obtain ⟨e⟩ := nonempty_iso_sectionDivisorLineBundle_tensorPow hs n
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp
      (isGloballyGenerated_sectionDivisorLineBundle_of_genus_eq_one hs hclosed n hn)
  obtain ⟨x, hx⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hgen 2 (by decide))) p
  obtain ⟨y, hy⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hgen 3 (by decide))) p
  let v (i : Fin 6) := g.cohomologyPullback M 0
    ((cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i))
  have hlin : LinearIndependent k v := linearIndependent_pullback_weierstrassPoleMonomials
    (k := k) g L p' z x y (hz.trans_ne hz') hgpz (hp.symm ▸ hx) (hp.symm ▸ hy)
  have hgenus := (H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1
    (IsLocalRing.PrimeSpectrum.comap_residue R default)).trans hg
  have hdim := finrank_cohomology_pullback_objTensorPow_sectionDivisorLineBundle_of_genus_eq_one
    hs 6 (by decide) k hgenus H
  have hcard : Fintype.card (Fin 6) =
      Module.finrank k (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    (Fintype.card_fin 6).trans hdim.symm
  let b := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hb (i : Fin 6) : b i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard) i
  exact ⟨z, x, y, hD, hx, hy, ⟨b, hb⟩,
    exists_basis_and_existsUnique_weierstrassPoleRelation hs hg H z x y b (fun i ↦ (hb i).symm)⟩

end TauCeti.AlgebraicGeometry
