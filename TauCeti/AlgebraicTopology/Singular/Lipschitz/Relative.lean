/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso

/-!
# Relative Lipschitz singular chains

For a subspace of a pseudo-extended metric space, take the quotient of its ambient Lipschitz
chains by the subspace Lipschitz chains. The natural comparison with the ordinary
relative singular complex is a quasi-isomorphism whenever the two absolute
comparisons are quasi-isomorphisms.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.TopCat

universe u

variable {X : Type u} [PseudoEMetricSpace X] (A : Set X)

/-- The inclusion of the Lipschitz chains of a subspace into the ambient chains. -/
def lipschitzSingularChainSubtypeInclusion :
    lipschitzSingularChainComplex A ⟶ lipschitzSingularChainComplex X :=
  isometry_subtypeVal.lipschitzWith.lipschitzSingularChainMap

/-- The subtype inclusion is the native Lipschitz pushforward along the subtype value map. -/
theorem lipschitzSingularChainSubtypeInclusion_def :
    lipschitzSingularChainSubtypeInclusion A =
      isometry_subtypeVal.lipschitzWith.lipschitzSingularChainMap := by
  unfold lipschitzSingularChainSubtypeInclusion
  rfl

/-- The relative integral Lipschitz singular chain complex of a subspace. -/
abbrev relativeLipschitzSingularChainComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (lipschitzSingularChainSubtypeInclusion A)

private abbrev ordinaryPair := TopPair.ofSubset (X := TopCat.of X) A

/-- Absolute comparison commutes with the subspace inclusion on singular chains. -/
@[reassoc (attr := simp)]
theorem lipschitzSingularChainSubtypeInclusion_comp_inclusion :
    lipschitzSingularChainSubtypeInclusion A ≫ lipschitzSingularChainInclusion X =
      lipschitzSingularChainInclusion A ≫
        ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexShortComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).f := by
  have hι : TopCat.ofHom ⟨Subtype.val, isometry_subtypeVal.lipschitzWith.continuous⟩ =
      TopCat.ofHom (ContinuousMap.subtypeVal A) :=
    TopCat.ext fun _ ↦ rfl
  rw [lipschitzSingularChainSubtypeInclusion_def, LipschitzWith.lipschitzSingularChainMap_inclusion,
    hι, TopPair.ofSubset_singularChainComplexShortComplex_f]
  -- The remaining sides differ only in writing the subspace as `{x // x ∈ A}` or `↥A`.
  rfl

/-- A subspace includes into ambient Lipschitz singular chains by a monomorphism. -/
instance mono_lipschitzSingularChainSubtypeInclusion :
    Mono (lipschitzSingularChainSubtypeInclusion A) := by
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let S := (ordinaryPair A).singularChainComplexShortComplex R
  have h : S.ShortExact := (ordinaryPair A).shortExact_singularChainComplexShortComplex R
  have hmono : Mono (lipschitzSingularChainInclusion A ≫ S.f) :=
    mono_comp' inferInstance h.mono_f
  have hfac : lipschitzSingularChainSubtypeInclusion A ≫ lipschitzSingularChainInclusion X =
      lipschitzSingularChainInclusion A ≫ S.f :=
    lipschitzSingularChainSubtypeInclusion_comp_inclusion A
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hmono hfac

/-- The comparison from relative Lipschitz singular chains to relative singular chains. -/
def relativeLipschitzSingularChainInclusion :
    relativeLipschitzSingularChainComplex A ⟶
      (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) :=
  cokernel.map (lipschitzSingularChainSubtypeInclusion A)
      (((AlgebraicTopology.singularChainComplexFunctor _).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (ordinaryPair A).map)
      (lipschitzSingularChainInclusion A) (lipschitzSingularChainInclusion X)
      (lipschitzSingularChainSubtypeInclusion_comp_inclusion A).symm ≫
    ((ordinaryPair A).cokernelSingularChainComplexIso (ModuleCat.of ℤ (ULift.{u} ℤ))).hom

/-- The relative comparison commutes with passage to the quotient complex. -/
@[reassoc (attr := simp)]
theorem cokernel_π_relativeLipschitzSingularChainInclusion :
    cokernel.π (lipschitzSingularChainSubtypeInclusion A) ≫
        relativeLipschitzSingularChainInclusion A =
      lipschitzSingularChainInclusion X ≫
        ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexπ
          (ModuleCat.of ℤ (ULift.{u} ℤ))) :=
  (cokernel.π_desc_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <|
    congrArg (_ ≫ ·) (TopPair.π_cokernelSingularChainComplexIso_hom _ _)

/-- Quasi-isomorphisms of absolute Lipschitz chains on the ambient space and subspace
induce a quasi-isomorphism of the relative complexes. -/
theorem quasiIso_relativeLipschitzSingularChainInclusion
    (hX : QuasiIso (lipschitzSingularChainInclusion X))
    (hA : QuasiIso (lipschitzSingularChainInclusion A)) :
    QuasiIso (relativeLipschitzSingularChainInclusion A) := by
  let f := ((AlgebraicTopology.singularChainComplexFunctor _).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (ordinaryPair A).map
  have : Mono f := by
    have h := ((ordinaryPair A).shortExact_singularChainComplexShortComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).mono_f
    rwa [TopPair.ofSubset_singularChainComplexShortComplex_f, ← TopPair.ofSubset_map] at h
  -- The absolute comparisons are passed explicitly: their codomains are written with
  -- `TopCat.of` rather than the fields of the pair, so instance search does not find them.
  have := @HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _ _ _ _ _
    (lipschitzSingularChainSubtypeInclusion A) f _ _ (lipschitzSingularChainInclusion A)
    (lipschitzSingularChainInclusion X) (lipschitzSingularChainSubtypeInclusion_comp_inclusion A)
    hA hX
  rw [relativeLipschitzSingularChainInclusion]
  infer_instance

end TauCeti.TopCat
