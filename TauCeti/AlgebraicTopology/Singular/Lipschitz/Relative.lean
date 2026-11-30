/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Relative Lipschitz singular chains

For a subspace of a pseudometric space, take the quotient of its ambient Lipschitz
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

/-- The relative integral Lipschitz singular chain complex of a subspace. -/
abbrev relativeLipschitzSingularChainComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (lipschitzSingularChainSubtypeInclusion A)

private abbrev ordinaryPair := TopPair.ofSubset (X := TopCat.of X) A

/-- Absolute comparison commutes with the subspace inclusion on singular chains. -/
@[reassoc]
theorem lipschitzSingularChainSubtypeInclusion_comp_inclusion :
    lipschitzSingularChainSubtypeInclusion A ≫ lipschitzSingularChainInclusion X =
      lipschitzSingularChainInclusion A ≫
        ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexShortComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).f := by
  rw [lipschitzSingularChainSubtypeInclusion, LipschitzWith.lipschitzSingularChainMap_inclusion]
  rfl

/-- A subspace includes into ambient Lipschitz singular chains by a monomorphism. -/
instance mono_lipschitzSingularChainSubtypeInclusion :
    Mono (lipschitzSingularChainSubtypeInclusion A) := by
  have h := (ordinaryPair A).shortExact_singularChainComplexShortComplex
    (ModuleCat.of ℤ (ULift.{u} ℤ))
  let S := (ordinaryPair A).singularChainComplexShortComplex (ModuleCat.of ℤ (ULift.{u} ℤ))
  have hcomp : Mono (lipschitzSingularChainInclusion A ≫ S.f) :=
    @mono_comp _ _ _ _ _ _ inferInstance _ h.mono_f
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hcomp
    (lipschitzSingularChainSubtypeInclusion_comp_inclusion A)

/-- The comparison from relative Lipschitz singular chains to relative singular chains. -/
def relativeLipschitzSingularChainInclusion :
    relativeLipschitzSingularChainComplex A ⟶
      (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) :=
  cokernel.desc _
    (lipschitzSingularChainInclusion X ≫
      (ordinaryPair A).singularChainComplexπ (ModuleCat.of ℤ (ULift.{u} ℤ)))
    (by
      let S := (ordinaryPair A).singularChainComplexShortComplex (ModuleCat.of ℤ (ULift.{u} ℤ))
      exact calc
        _ = (lipschitzSingularChainSubtypeInclusion A ≫ lipschitzSingularChainInclusion X) ≫ S.g :=
          (Category.assoc _ _ _).symm
        _ = (lipschitzSingularChainInclusion A ≫ S.f) ≫ S.g :=
          congrArg (· ≫ S.g) (lipschitzSingularChainSubtypeInclusion_comp_inclusion A)
        _ = lipschitzSingularChainInclusion A ≫ (S.f ≫ S.g) := Category.assoc _ _ _
        _ = lipschitzSingularChainInclusion A ≫ 0 :=
          congrArg (lipschitzSingularChainInclusion A ≫ ·) S.zero
        _ = 0 := comp_zero)

/-- The relative comparison commutes with passage to the quotient complex. -/
@[reassoc]
theorem cokernel_π_relativeLipschitzSingularChainInclusion :
    cokernel.π (lipschitzSingularChainSubtypeInclusion A) ≫
        relativeLipschitzSingularChainInclusion A =
      lipschitzSingularChainInclusion X ≫
        ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexπ
          (ModuleCat.of ℤ (ULift.{u} ℤ))) :=
  cokernel.π_desc _ _ _

private def relativeLipschitzSingularShortComplexHom :
    ShortComplex.cokernelSequence (lipschitzSingularChainSubtypeInclusion A) ⟶
      (ordinaryPair A).singularChainComplexShortComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) where
  τ₁ := lipschitzSingularChainInclusion A
  τ₂ := lipschitzSingularChainInclusion X
  τ₃ := relativeLipschitzSingularChainInclusion A
  comm₁₂ := (lipschitzSingularChainSubtypeInclusion_comp_inclusion A).symm
  comm₂₃ := (cokernel_π_relativeLipschitzSingularChainInclusion A).symm

/-- Quasi-isomorphisms of absolute Lipschitz chains on the ambient space and subspace
induce a quasi-isomorphism of the relative complexes. -/
theorem quasiIso_relativeLipschitzSingularChainInclusion
    (hX : QuasiIso (lipschitzSingularChainInclusion X))
    (hA : QuasiIso (lipschitzSingularChainInclusion A)) :
    QuasiIso (relativeLipschitzSingularChainInclusion A) := by
  let f := lipschitzSingularChainSubtypeInclusion A
  have h : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := inferInstanceAs (Mono (lipschitzSingularChainSubtypeInclusion A)) }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativeLipschitzSingularShortComplexHom A)
    h ((ordinaryPair A).shortExact_singularChainComplexShortComplex (ModuleCat.of ℤ (ULift.{u} ℤ)))
    hA hX

end TauCeti.TopCat
