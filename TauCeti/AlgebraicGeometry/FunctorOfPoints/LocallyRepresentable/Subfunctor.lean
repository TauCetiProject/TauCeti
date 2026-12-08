/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Composition
import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Zariski
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Sheaf
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Open and closed subfunctors of FOP schemes

Let `R` be a commutative ring and `F` a FOP scheme over `R`, that is, a Zariski sheaf on the
algebraic affine site `(CommAlgCat R)ᵒᵖ` with a Zariski-jointly surjective family of open
representable subfunctors. This file shows that open and closed subfunctors of `F` are again FOP
schemes, and that being a FOP scheme is local for open covers.

The basic tool is locality: a Zariski sheaf covered by open subfunctors which are themselves FOP
schemes is a FOP scheme, using the images of their affine charts. The affine open `D(I) ⊆ h_A` is a
FOP scheme, covered by the principal opens `D(f) ≅ h_(A[1/f])` for `f ∈ I`, although it need not
be representable. Hence every open subfunctor of a representable functor is a FOP scheme, and the
general open case follows by locality from the affine charts of `F`. A closed subfunctor of a
representable functor is representable, by `V(I) ≅ h_(A ⧸ I)`, so the traces of the affine charts
of `F` on a closed subfunctor are affine charts of it.

## Main results

* `TauCeti.FunctorOfPoints.IsLocallyRepresentable.of_jointlySurjectiveZariski`: a Zariski sheaf
  with a Zariski-jointly surjective family of open subfunctors that are FOP schemes is a FOP
  scheme.
* `TauCeti.FunctorOfPoints.isLocallyRepresentable_openSubfunctor`: the affine open `D(I) ⊆ h_A` is
  a FOP scheme.
* `TauCeti.FunctorOfPoints.IsOpenSubfunctor.isLocallyRepresentable`,
  `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isLocallyRepresentable`: open and closed subfunctors
  of FOP schemes are FOP schemes.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isRepresentable`: a closed subfunctor of a
  representable functor is representable.
* `TauCeti.FunctorOfPoints.IsOpenImmersion.isLocallyRepresentable`,
  `TauCeti.FunctorOfPoints.IsClosedImmersion.isLocallyRepresentable`: the source of an open or
  closed immersion into a FOP scheme is a FOP scheme.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.11 and I.2.4.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.12.
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat Subfunctor

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F F' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-! ### Locality -/

/-- Being a FOP scheme is local for open covers: a Zariski sheaf with a Zariski-jointly surjective
family of open subfunctors, each of which is a FOP scheme, is a FOP scheme. -/
theorem IsLocallyRepresentable.of_jointlySurjectiveZariski {ι : Type u} {U : ι → Subfunctor F}
    (hF : Presheaf.IsSheaf (zariskiTopology R) F) (hU : ∀ i, IsOpenSubfunctor (U i))
    (hUF : ∀ i, IsLocallyRepresentable (U i).toFunctor) (hcov : JointlySurjectiveZariski U) :
    IsLocallyRepresentable F where
  isSheaf := hF
  exists_cover := by
    choose κ V hVo hVr hVc using fun i ↦ (hUF i).exists_cover
    refine ⟨Σ i, κ i, fun j ↦ (V j.1 j.2).image (U j.1).ι,
      fun j ↦ (hU j.1).image_ι (hVo j.1 j.2), fun j ↦ ?_, ?_⟩
    · have := hVr j.1 j.2
      exact isRepresentable_of_natIso _
        (isoOfRangeEq ((V j.1 j.2).ι ≫ (U j.1).ι) (by rw [range_comp, range_ι]))
    rw [jointlySurjectiveZariski_iff_sieveOfSection] at hcov ⊢
    intro A x
    -- Along an arrow `g` on which `x` lands in some `U i`, the cover of `U i` by the `V i k`
    -- refines to a covering sieve on which `x` lands in their images.
    refine (zariskiTopology R).transitive (hcov A x) _ fun B g hg ↦ ?_
    rw [mem_sieveOfSection_iff, iSup_obj, Set.mem_iUnion] at hg
    obtain ⟨i, hi⟩ := hg
    refine (zariskiTopology R).superset_covering (fun C h hh ↦ ?_)
      ((jointlySurjectiveZariski_iff_sieveOfSection _).1 (hVc i) B.unop ⟨_, hi⟩)
    rw [mem_sieveOfSection_iff, iSup_obj, Set.mem_iUnion] at hh
    obtain ⟨k, hk⟩ := hh
    rw [Sieve.pullback_apply, mem_sieveOfSection_iff, iSup_obj, Set.mem_iUnion]
    exact ⟨⟨i, k⟩, _, hk, by simp [op_comp]⟩

/-! ### Open subfunctors -/

/-- The affine open `D(I) ⊆ h_A` is a FOP scheme, although it need not be representable. -/
theorem isLocallyRepresentable_openSubfunctor (A : CommAlgCat.{u} R) (I : Ideal A) :
    IsLocallyRepresentable (openSubfunctor A I).toFunctor where
  isSheaf := (isSheaf_iff_isSheaf_of_type _ _).2 <|
    (isOpenSubfunctor_openSubfunctor A I).isSheaf <| (isSheaf_iff_isSheaf_of_type _ _).1
      (isLocallyRepresentable_of_isRepresentable (yoneda.obj (op A))).isSheaf
  exists_cover := by
    refine ⟨I, fun f ↦ (openSubfunctor A (Ideal.span {(f : A)})).preimage (openSubfunctor A I).ι,
      fun f ↦ (isOpenSubfunctor_openSubfunctor A _).preimage _, fun f ↦ ?_, ?_⟩
    · exact isRepresentable_of_natIso _ <| openSubfunctorAwayIso (f : A) ≪≫
        (preimageιIso (inf_eq_right.2 (openSubfunctor_span_singleton_le f.property))).symm
    rw [jointlySurjectiveZariski_iff_sieveOfSection]
    rintro B ⟨φ, hφ⟩
    refine (zariskiTopology R).superset_covering (fun C g hg ↦ ?_)
      (sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology hφ)
    rw [mem_sieveOfSection_iff, iSup_obj, Set.mem_iUnion] at hg ⊢
    exact hg

/-- An open subfunctor of a representable functor is a FOP scheme: at the universal point it is an
affine open `D(I)`. -/
private theorem IsOpenSubfunctor.isLocallyRepresentable_of_isRepresentable [F.IsRepresentable]
    {G : Subfunctor F} (hG : IsOpenSubfunctor G) : IsLocallyRepresentable G.toFunctor := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff_preimage G).1 hG F.reprX.unop (yonedaEquiv F.reprW.hom)
  rw [Equiv.symm_apply_apply] at hI
  have := isLocallyRepresentable_openSubfunctor _ I
  rw [← hI] at this
  exact this.of_iso (asIso (G.fromPreimage F.reprW.hom))

/-- An open subfunctor of a FOP scheme is a FOP scheme. -/
theorem IsOpenSubfunctor.isLocallyRepresentable {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    (hF : IsLocallyRepresentable F) : IsLocallyRepresentable G.toFunctor := by
  obtain ⟨ι, U, hUo, hUr, hUc⟩ := hF.exists_cover
  refine .of_jointlySurjectiveZariski (U := fun i ↦ (U i).preimage G.ι)
    ((isSheaf_iff_isSheaf_of_type _ _).2 <|
      hG.isSheaf <| (isSheaf_iff_isSheaf_of_type _ _).1 hF.isSheaf)
    (fun i ↦ (hUo i).preimage _) (fun i ↦ ?_) (hUc.preimage G.ι)
  have := hUr i
  exact (hG.preimage (U i).ι).isLocallyRepresentable_of_isRepresentable.of_iso <|
    preimageιIso rfl ≪≫ (preimageιIso (inf_comm _ _)).symm

/-! ### Closed subfunctors -/

/-- A closed subfunctor of a representable functor is representable: if `F` is represented by
`A`, the subfunctor is represented by a quotient `A ⧸ I`. -/
theorem IsClosedSubfunctor.isRepresentable [F.IsRepresentable] {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) : G.toFunctor.IsRepresentable := by
  obtain ⟨I, hI⟩ :=
    (isClosedSubfunctor_iff_preimage G).1 hG F.reprX.unop (yonedaEquiv F.reprW.hom)
  rw [Equiv.symm_apply_apply] at hI
  have : (G.preimage F.reprW.hom).toFunctor.IsRepresentable := by
    rw [hI]
    exact isRepresentable_of_natIso _ (closedSubfunctorIso _ I)
  exact isRepresentable_of_natIso _ (asIso (G.fromPreimage F.reprW.hom))

/-- A closed subfunctor of a FOP scheme is a FOP scheme. -/
theorem IsClosedSubfunctor.isLocallyRepresentable {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    (hF : IsLocallyRepresentable F) : IsLocallyRepresentable G.toFunctor where
  isSheaf := (isSheaf_iff_isSheaf_of_type _ _).2 <|
    hG.isSheaf <| (isSheaf_iff_isSheaf_of_type _ _).1 hF.isSheaf
  exists_cover := by
    obtain ⟨ι, U, hUo, hUr, hUc⟩ := hF.exists_cover
    refine ⟨ι, fun i ↦ (U i).preimage G.ι, fun i ↦ (hUo i).preimage _, fun i ↦ ?_,
      hUc.preimage G.ι⟩
    have := hUr i
    have := (hG.preimage (U i).ι).isRepresentable
    exact isRepresentable_of_natIso _ (preimageιIso rfl ≪≫ (preimageιIso (inf_comm _ _)).symm)

/-! ### Immersions -/

/-- The source of an open immersion into a FOP scheme is a FOP scheme. -/
theorem IsOpenImmersion.isLocallyRepresentable {p : F' ⟶ F} (hp : IsOpenImmersion p)
    (hF : IsLocallyRepresentable F) : IsLocallyRepresentable F' :=
  have := hp.mono
  (hp.isOpenSubfunctor_range.isLocallyRepresentable hF).of_iso (isoOfRangeEq p rfl).symm

/-- The source of a closed immersion into a FOP scheme is a FOP scheme. -/
theorem IsClosedImmersion.isLocallyRepresentable {p : F' ⟶ F} (hp : IsClosedImmersion p)
    (hF : IsLocallyRepresentable F) : IsLocallyRepresentable F' :=
  have := hp.mono
  (hp.isClosedSubfunctor_range.isLocallyRepresentable hF).of_iso (isoOfRangeEq p rfl).symm

end TauCeti.FunctorOfPoints
