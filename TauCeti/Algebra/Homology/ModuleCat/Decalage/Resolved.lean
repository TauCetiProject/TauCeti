/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Free
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.LeftResolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Principal décalage on functorial K-flat resolutions

Apply normalized décalage to the functorial cellular resolution of an unbounded
complex of modules. The resolution has flat terms, so a regular parameter acts
injectively in every degree. The resulting endofunctor preserves quasi-isomorphisms
and admits a natural comparison with ordinary décalage on regular complexes.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex

variable (R : Type u) [CommRing R]

/-- Functorial cellular resolution by K-flat complexes with flat terms. -/
abbrev moduleCellularResolution :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  kFlatResolutionFunctor (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit

/-- Natural augmentation of the functorial cellular resolution. -/
abbrev moduleCellularResolutionπ : moduleCellularResolution R ⟶ 𝟭 _ :=
  kFlatResolutionNatTrans (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit

variable {R} (C : CochainComplex (ModuleCat.{u} R) ℤ)

lemma isKFlat_moduleCellularResolution : ((moduleCellularResolution R).obj C).IsKFlat := by
  unfold moduleCellularResolution
  infer_instance

instance flat_moduleCellularResolution_X (n : ℤ) :
    Module.Flat R (((moduleCellularResolution R).obj C).X n) := by
  unfold moduleCellularResolution
  rw [kFlatResolutionFunctor_obj]
  apply (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mpr
  exact preservesFiniteLimits_tensorLeft_kFlatResolution_X _ _ _ _

lemma quasiIso_moduleCellularResolutionπ : QuasiIso ((moduleCellularResolutionπ R).app C) := by
  unfold moduleCellularResolutionπ
  infer_instance

variable {C} {D : CochainComplex (ModuleCat.{u} R) ℤ}

instance quasiIso_moduleCellularResolution_map (φ : C ⟶ D) [QuasiIso φ] :
    QuasiIso ((moduleCellularResolution R).map φ) := by
  have := quasiIso_moduleCellularResolutionπ C
  have := quasiIso_moduleCellularResolutionπ D
  have : QuasiIso ((moduleCellularResolution R).map φ ≫ (moduleCellularResolutionπ R).app D) := by
    rw [(moduleCellularResolutionπ R).naturality, Functor.id_map]
    infer_instance
  exact quasiIso_of_comp_right _ ((moduleCellularResolutionπ R).app D)

variable {f : R} (hf : IsRegular f)

include hf in
lemma isSMulRegular_moduleCellularResolution_X (C : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    IsSMulRegular (((moduleCellularResolution R).obj C).X n) f :=
  Module.Flat.isSMulRegular_of_isRegular hf

/-- The cochain-level functor computing derived principal décalage. -/
@[expose]
def resolvedPrincipalDecalage :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj K := ((moduleCellularResolution R).obj K).principalDecalage f
    (isSMulRegular_moduleCellularResolution_X hf K)
  map {K L} φ := principalDecalageMap (isSMulRegular_moduleCellularResolution_X hf K)
    (isSMulRegular_moduleCellularResolution_X hf L) ((moduleCellularResolution R).map φ)
  map_id K := by rw [CategoryTheory.Functor.map_id, principalDecalageMap_id]
  map_comp {K L M} φ ψ := by
    rw [Functor.map_comp, principalDecalageMap_comp _
      (isSMulRegular_moduleCellularResolution_X hf L)]

instance quasiIso_resolvedPrincipalDecalage_map (φ : C ⟶ D) [QuasiIso φ] :
    QuasiIso ((resolvedPrincipalDecalage hf).map φ) := by
  change QuasiIso (principalDecalageMap _ _ ((moduleCellularResolution R).map φ))
  infer_instance

variable (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- Comparison on a regular representative, induced by the augmentation. -/
abbrev resolvedPrincipalDecalageπ :
    (resolvedPrincipalDecalage hf).obj C ⟶ C.principalDecalage f hC :=
  principalDecalageMap (isSMulRegular_moduleCellularResolution_X hf C) hC
    ((moduleCellularResolutionπ R).app C)

instance quasiIso_resolvedPrincipalDecalageπ : QuasiIso (resolvedPrincipalDecalageπ hf hC) := by
  exact @quasiIso_principalDecalageMap R _ _ f (isSMulRegular_moduleCellularResolution_X hf C)
    C hC ((moduleCellularResolutionπ R).app C) (quasiIso_moduleCellularResolutionπ C)

@[reassoc]
lemma resolvedPrincipalDecalageπ_naturality (φ : C ⟶ D) :
    (resolvedPrincipalDecalage hf).map φ ≫ resolvedPrincipalDecalageπ hf hD =
      resolvedPrincipalDecalageπ hf hC ≫ principalDecalageMap hC hD φ := by
  unfold resolvedPrincipalDecalageπ
  change principalDecalageMap _ _ ((moduleCellularResolution R).map φ) ≫ _ = _
  erw [← principalDecalageMap_comp, ← principalDecalageMap_comp,
    (moduleCellularResolutionπ R).naturality, Functor.id_map]

end CochainComplex
