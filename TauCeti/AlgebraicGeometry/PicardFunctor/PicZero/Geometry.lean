/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Surjective
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Universally closed and geometrically irreducible degree-zero Picard schemes

The degree-zero Picard scheme of a smooth proper geometrically connected family is universally
closed under a uniform bound on the geometric genera, and geometrically irreducible without
a uniform bound. Pullback along the curve gives a diagonal section, so the normalized ordered
Abel–Jacobi map supplies a surjective cover. The geometric properties descend to the original
base. With separatedness and local finite type, the Picard scheme is proper.

## References

* The Stacks Project, *Picard schemes of curves*, Tag 0BA0.
-/

public section

open CategoryTheory Limits MonoidalCategory
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {J : Over S}
  (rJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
private theorem geometricGenusBound_pullback {S' : Scheme.{u}} (g : S' ⟶ S) {d : ℕ}
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (h : Spec (.of K) ⟶ S),
      letI : (pullback h f).Over (Spec (.of K)) := ⟨pullback.fst h f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback h f)).obj 1) ≤ d)
    (K : Type u) [Field K] [IsAlgClosed K] (h : Spec (.of K) ⟶ S') :
    letI : (pullback h (pullback.fst g f)).Over (Spec (.of K)) := ⟨pullback.fst h _⟩
    finrank K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (pullback h (pullback.fst g f))).obj 1) ≤ d := by
  let : (pullback h (pullback.fst g f)).Over (Spec (.of K)) := ⟨pullback.fst h _⟩
  let : (pullback (h ≫ g) f).Over (Spec (.of K)) := ⟨pullback.fst _ f⟩
  let e := pullbackRightPullbackFstIso g f h
  have : e.hom.IsOver (Spec (.of K)) := ⟨pullbackRightPullbackFstIso_hom_fst g f h⟩
  exact (e.hom.finrank_cohomology_trivial_of_isIso K 1).le.trans (hd K (h ≫ g))

include rJ in
private theorem picZero_properties_of_section {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (d : ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    UniversallyClosed J.hom ∧ GeometricallyIrreducible J.hom := by
  let a := Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ rJ d
  have : Surjective a.left := lift_π_comp_orderedAbelJacobi_surjective f hx₀ rJ d hd
  have : IsProper (tensorPow (Over.mk f) d).hom :=
    @isProper_tensorPow_hom S (Over.mk f) ‹IsProper f› d
  have : UniversallyClosed (a.left ≫ J.hom) := by rw [Over.w]; infer_instance
  have := SmoothOfRelativeDimension.smooth 1 f
  have hf : GeometricallyIntegral (Over.mk f).hom := Smooth.geometricallyIntegral f
  have : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  have : GeometricallyIrreducible (a.left ≫ J.hom) := by rw [Over.w]; infer_instance
  exact ⟨UniversallyClosed.of_comp_surjective a.left J.hom,
    GeometricallyIrreducible.of_comp_of_surjective a.left J.hom⟩

include rJ in
/-- The degree-zero Picard scheme is universally closed under a bound on geometric genera. -/
theorem universallyClosed_picZero_of_representableBy (d : ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d) :
    UniversallyClosed J.hom := by
  have hclosed := (picZero_properties_of_section (pullback.fst f f)
    (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f f rJ) (pullback.diagonal_fst f) d
    (geometricGenusBound_pullback f f hd)).1
  -- The structure map of the pulled-back representative is the second projection.
  change UniversallyClosed (pullback.snd J.hom f) at hclosed
  have : UniversallyClosed (pullback.fst J.hom f ≫ J.hom) := by
    rw [pullback.condition]
    infer_instance
  exact UniversallyClosed.of_comp_surjective (pullback.fst J.hom f) J.hom

include rJ in
/-- The degree-zero Picard scheme has geometrically irreducible fibres. No uniform bound on
the fibre genera is required. -/
theorem geometricallyIrreducible_picZero_of_representableBy : GeometricallyIrreducible J.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ g ↦ ?_⟩
  let L := AlgebraicClosure K
  let t : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let Y := pullback (t ≫ g) f
  let π : Y ⟶ Spec (.of L) := pullback.fst (t ≫ g) f
  let : Y.Over (Spec (.of L)) := ⟨π⟩
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated π
  have : Nonempty Y := (Scheme.Hom.surjective π).nonempty
  obtain ⟨p, hp, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem π Set.univ_nonempty
  have hirred := (picZero_properties_of_section π
    (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f (t ≫ g) rJ)
    hp (finrank L (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1))
    (fun M _ _ h ↦ (finrank_cohomology_trivial_pullback L M h 1).le)).2
  have hL : IrreducibleSpace ↥(pullback J.hom (t ≫ g)) :=
    self_of_isIntegral_of_geometrically hirred.geometrically_irreducibleSpace
  have hK : IrreducibleSpace ↥(pullback t (pullback.fst g J.hom)) := by
    let e := pullbackRightPullbackFstIso g J.hom t
    let e' := pullbackSymmetry (t ≫ g) J.hom
    exact (e ≪≫ e').hom.homeomorph.irreducibleSpace_iff.mpr hL
  have : IrreducibleSpace ↥(pullback g J.hom) :=
    (pullback.snd t (pullback.fst g J.hom)).surjective.irreducibleSpace
      (pullback.snd t (pullback.fst g J.hom)).continuous
  exact (pullbackSymmetry J.hom g).hom.homeomorph.irreducibleSpace_iff.mpr ‹_›

include rJ in
/-- A separated, locally finite type degree-zero Picard scheme is proper under the geometric
genus bound. -/
theorem isProper_picZero_of_representableBy (d : ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d)
    [IsSeparated J.hom] [LocallyOfFiniteType J.hom] :
    IsProper J.hom := by
  have := universallyClosed_picZero_of_representableBy f rJ d hd
  exact ⟨⟩

end

end TauCeti.AlgebraicGeometry
