/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Relative projective cohomology over a separated base

Over an affine open of the target, a closed immersion of the source into projective space
over the ground ring induces a closed immersion into projective space over the affine
open. This gives coherence of the direct image of a finite type quasi-coherent module
over a locally Noetherian base. The induced immersion preserves the twists. A finite
affine cover of the compact image gives a common Serre vanishing bound on the target.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Theorem 8.8.
* The Stacks Project, Tags 01XT and 02O5.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

open TauCeti.SymmetricAlgebra

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
  {Y X : Scheme.{u}} (π : Y ⟶ X) (f : X ⟶ Spec (.of R))
  (e : Y ⟶ Proj (homogeneousSubmodule R M))

private theorem exists_closedImmersion_restrict [IsSeparated f] [IsClosedImmersion e]
    (he : e ≫ projToSpec R M = π ≫ f) (U : X.Opens)
    {A : Type u} [CommRing A] [algebra : Algebra R A] (j : U.toScheme ⟶ Spec (.of A)) [IsIso j]
    (hj : U.ι ≫ f = j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ i : (π ⁻¹ᵁ U).toScheme ⟶ Proj (homogeneousSubmodule A (A ⊗[R] M)),
      IsClosedImmersion i ∧
      i ≫ projToSpec A (A ⊗[R] M) = π ∣_ U ≫ j ∧
      i ≫ (Proj.symmetricAlgebraScalarTensorIso R A M).hom ≫
        Proj.baseChangeProjection (homogeneousSubmodule R M) A = (π ⁻¹ᵁ U).ι ≫ e := by
  let p := Proj.toSpecCoeff (homogeneousSubmodule R M)
  have he' : e ≫ p = π ≫ f := by
    simpa only [p, Proj.toSpecCoeff_homogeneousSubmodule] using he
  let v := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let a := (isPullback_morphismRestrict π U).flip.isoPullback
  let b := pullback.mapDesc π U.ι f
  let c := pullback.lift (f := p) (g := U.ι ≫ f)
    (pullback.fst (π ≫ f) (U.ι ≫ f) ≫ e) (pullback.snd _ _)
    (by simp [he', pullback.condition])
  have : IsClosedImmersion c :=
    MorphismProperty.pullbackLift_fst_snd (U.ι ≫ f) he'.symm ‹IsClosedImmersion e›
  let d := pullback.map p (U.ι ≫ f) p v (𝟙 _) j (𝟙 _)
    (by simp) (by simpa [v] using hj)
  let k := Proj.symmetricAlgebraBaseChangeIso R A M
  let i := a.hom ≫ b ≫ c ≫ d ≫ k.inv
  refine ⟨i, inferInstance, ?_, ?_⟩
  · rw [← Proj.toSpecCoeff_homogeneousSubmodule]
    have hk : k.inv ≫ Proj.toSpecCoeff (homogeneousSubmodule A (A ⊗[R] M)) =
        pullback.snd p v :=
      Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff R A M
    simp [i, hk, d, c, b, a]
  · have hk : k.inv ≫ (Proj.symmetricAlgebraScalarTensorIso R A M).hom ≫
          Proj.baseChangeProjection (homogeneousSubmodule R M) A = pullback.fst p v := by
      rw [← Proj.symmetricAlgebraBaseChangeIso_hom_fst R A M]
      exact k.inv_hom_id_assoc _
    simp only [i, Category.assoc, hk]
    simp [d, c, b, a]

private def restrictTwistIso
    (U : X.Opens) {A : Type u} [CommRing A] [Algebra R A]
    (i : (π ⁻¹ᵁ U).toScheme ⟶ Proj (homogeneousSubmodule A (A ⊗[R] M)))
    (hi : i ≫ (Proj.symmetricAlgebraScalarTensorIso R A M).hom ≫
      Proj.baseChangeProjection (homogeneousSubmodule R M) A = (π ⁻¹ᵁ U).ι ≫ e)
    (F : Y.Modules) (m : ℤ) :
    (F ⊗ (Scheme.Modules.pullback e).obj (Proj.twistingSheaf (homogeneousSubmodule R M) m)).restrict
        (π ⁻¹ᵁ U).ι ≅
      F.restrict (π ⁻¹ᵁ U).ι ⊗
        (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
          (homogeneousSubmodule A (A ⊗[R] M)) m) := by
  let V := π ⁻¹ᵁ U
  let L := Proj.twistingSheaf (homogeneousSubmodule R M) m
  let j := restrictFunctorIsoPullback V.ι
  let l : (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback e).obj L) ≅
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
        (homogeneousSubmodule A (A ⊗[R] M)) m) :=
    (pullbackCompIsoOfCommSq (CommSq.mk hi.symm)).app L ≪≫
      (Scheme.Modules.pullback i).mapIso
        (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R A M m)
  exact j.app _ ≪≫
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback V.ι) F
      ((Scheme.Modules.pullback e).obj L)) ≪≫
    ((j.app F).symm ⊗ᵢ l)

private theorem finitePresentation_pushforward_of_affineModel
    {W Z : Scheme.{u}} {A : Type u} [CommRing A] [noetherian : IsNoetherianRing A]
    (g : W ⟶ Z) (j : Z ⟶ Spec (.of A)) [IsIso j] [W.Over (Spec (.of A))]
    [W.IsProjectiveOver A] (hk : (W ↘ Spec (.of A)) = g ≫ j)
    (B : W.Modules) [B.IsQuasicoherent] [B.IsFiniteType] :
    ((Scheme.Modules.pushforward g).obj B).IsFinitePresentation := by
  let k := W ↘ Spec (.of A)
  have hFinite : ((Scheme.Modules.pushforward k).obj B).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Spec (.of A)).ringCatSheaf).prop_of_iso
      (((W ↘ Spec (.of A)).higherDirectImageZeroIso).app B)
      (Scheme.IsProjectiveOver.isFinitePresentation_higherDirectImage A B 0)
  let G := (Scheme.Modules.pushforward g).obj B
  have ej : (Scheme.Modules.pushforward (inv (inv j))).obj G ≅
      (Scheme.Modules.pushforward j).obj G :=
    (Scheme.Modules.pushforwardCongr IsIso.inv_inv).app G
  have eG : G.restrict (inv j) ≅ (Scheme.Modules.pushforward k).obj B :=
    (restrictFunctorIsoPullback (inv j)).app G ≪≫
      ((inv j).pullbackIsoPushforwardInv.app G) ≪≫ ej ≪≫
      (Scheme.Modules.pushforwardComp g j).app B ≪≫
      (Scheme.Modules.pushforwardCongr hk.symm).app B
  exact (isFinitePresentation_restrict_iff_of_isIso G (inv j)).mp
    ((SheafOfModules.isFinitePresentation (Spec (.of A)).ringCatSheaf).prop_of_iso
      eG.symm hFinite)

private theorem affineRestrict_twist [Module.Finite R M] [IsSeparated f]
    [IsClosedImmersion e] [IsLocallyNoetherian X] [IsProper π]
    (he : e ≫ projToSpec R M = π ≫ f) (U : X.affineOpens)
    (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ((Scheme.Modules.pushforward (π ∣_ U.val)).obj
      (F.restrict (π ⁻¹ᵁ U.val).ι)).IsFinitePresentation ∧
    ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q > 0,
      IsZero (((π ∣_ U.val).higherDirectImage q).obj
        ((F ⊗ (Scheme.Modules.pullback e).obj
          (Proj.twistingSheaf (homogeneousSubmodule R M) m)).restrict
          (π ⁻¹ᵁ U.val).ι)) := by
  let V := π ⁻¹ᵁ U.val
  have : IsAffine U.val.toScheme := U.property
  let A := Γ(U.val.toScheme, ⊤)
  let φ := (Scheme.ΓSpecIso (.of R)).inv ≫ (U.val.ι ≫ f).appTop
  let algebraRA : Algebra R A := φ.hom.toAlgebra
  let j := U.val.toScheme.isoSpec.hom
  have hjIso : IsIso j := by dsimp [j]; infer_instance
  have hj : U.val.ι ≫ f =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    symm
    -- The structure map of the chosen algebra is the composite defining `φ`.
    change j ≫ Spec.map φ = _
    rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom]
    simp
  obtain ⟨i, hi, hiSpec, hcomp⟩ :=
    exists_closedImmersion_restrict (A := A) (algebra := algebraRA) π f e he U.val j hj
  have hNoetherian : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.val.toScheme⟩
  let B := F.restrict V.ι
  let k := i ≫ projToSpec A (A ⊗[R] M)
  let : V.toScheme.Over (Spec (.of A)) := ⟨k⟩
  have : i.IsOver (Spec (.of A)) := ⟨rfl⟩
  have : V.toScheme.IsProjectiveOver A := Scheme.IsProjectiveOver.of_isClosedImmersion A i
  have hk : (V.toScheme ↘ Spec (.of A)) = (π ∣_ U.val) ≫ j := by
    -- The chosen structure map is the composite of the affine embedding and the projection.
    change k = _
    exact hiSpec
  refine ⟨finitePresentation_pushforward_of_affineModel (A := A) (noetherian := hNoetherian)
    (π ∣_ U.val) j hk B, ?_⟩
  obtain ⟨m₀, hm₀⟩ := i.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf
    (F.restrict V.ι)
  refine ⟨m₀, fun m hm q hq ↦ ?_⟩
  let C := (F ⊗ (Scheme.Modules.pullback e).obj
    (Proj.twistingSheaf (homogeneousSubmodule R M) m)).restrict V.ι
  have hB := restrictTwistIso π e U.val i hcomp F m
  have := hm₀ m hm q hq
  have : Subsingleton (Cohomology C q) :=
    (cohomologyAddEquivOfIso hB q).injective.subsingleton
  exact (π ∣_ U.val).isZero_higherDirectImage_of_subsingleton_cohomology C q

/-- Pushforward preserves coherence for a projective embedding over a locally Noetherian
separated base. The coefficient is a quasi-coherent module of finite type. -/
theorem isFinitePresentation_pushforward_of_projectiveEmbedding
    [Module.Finite R M] [IsSeparated f] [IsLocallyNoetherian X]
    [IsClosedImmersion e] (he : e ≫ projToSpec R M = π ≫ f)
    (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ((Scheme.Modules.pushforward π).obj F).IsFinitePresentation := by
  have : IsProper (π ≫ f) := he ▸ inferInstanceAs (IsProper (e ≫ projToSpec R M))
  have : IsProper π := IsProper.of_comp π f
  refine isFinitePresentation_of_isFinitePresentation_restrict _
    (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X) fun U ↦ ?_
  exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
    ((restrictPushforwardIso π U.val).app F).symm (affineRestrict_twist π f e he U F).1

/-- Serre vanishing over a locally Noetherian separated base for the twists from a
closed immersion into symmetric-algebra projective space over the ground ring. -/
theorem exists_isZero_higherDirectImage_tensor_pullback_twistingSheaf_of_isSeparated
    [Module.Finite R M] [IsSeparated f] [IsLocallyNoetherian X]
    [IsClosedImmersion e] (he : e ≫ projToSpec R M = π ≫ f)
    (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q > 0, IsZero ((π.higherDirectImage q).obj
      (F ⊗ (Scheme.Modules.pullback e).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) m))) := by
  have : IsProper (π ≫ f) := he ▸ inferInstanceAs (IsProper (e ≫ projToSpec R M))
  have : IsProper π := IsProper.of_comp π f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (π ≫ f)
  have hCompact : IsCompact (Set.range π) := isCompact_range π.continuous
  let V : X.Opens := ⟨(Set.range π)ᶜ, π.isClosedMap.isClosed_range.isOpen_compl⟩
  let U : X.affineOpens → X.Opens := Subtype.val
  have hU : ⨆ i, U i = ⊤ := iSup_affineOpens_eq_top X
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover (fun i ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) fun x _ ↦ Set.mem_iUnion.mpr
      (TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ trivial : x ∈ ⨆ i, U i))
  let W : Option s → X.Opens := fun i ↦ i.elim V fun j ↦ U j.val
  have hcover : ⨆ i, W i = ⊤ := by
    apply top_unique
    intro x _
    by_cases hxπ : x ∈ Set.range π
    · obtain ⟨i, his, hi⟩ : ∃ i ∈ s, x ∈ U i := by simpa using hs hxπ
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨i, his⟩, hi⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨none, hxπ⟩
  choose n hn using fun i : s ↦ (affineRestrict_twist π f e he i.val F).2
  obtain ⟨m₀, hm₀⟩ := (Set.finite_range n).bddAbove
  refine ⟨m₀, fun m hm q hq ↦ ?_⟩
  apply (π.isZero_higherDirectImage_iff_of_iSup_eq_top W hcover _ q).2
  rintro (_ | i)
  · have : IsEmpty (π ⁻¹ᵁ V).toScheme := by
      refine ⟨fun z ↦ ?_⟩
      have hz := z.property
      rw [Scheme.Hom.mem_preimage] at hz
      have hz' : π z.val ∉ Set.range π := by
        simpa only [V, TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff] using hz
      exact hz' (Set.mem_range_self z.val)
    exact (π ∣_ V).isZero_higherDirectImage_of_isEmpty _ q
  · exact hn i m ((hm₀ (Set.mem_range_self i)).trans hm) q hq

end

end AlgebraicGeometry.Scheme.Hom
