/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.ModuleSections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Completed module sections on infinitesimal fibres

For a scheme over an affine base and an ideal of the base ring,
`Scheme.Modules.completedSectionsToFormalSections` sends the adic completion of global
sections of a module to the compatible sections on the infinitesimal fibres. The map factors
at each level through the quotient by the corresponding power of the ideal and is natural
in the module.

See [Stacks, Theorem 30.20.5](https://stacks.math.columbia.edu/tag/02OC) for the comparison.
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.CompactCoefficients

universe u

namespace AlgebraicGeometry.Scheme.Modules

open IdealSheafData

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) (J : Ideal R)

local notation "pX" => (X ↘ Spec (CommRingCat.of R))
local notation "K" => comap (ofIdealSpec J) pX
local notation "ι" => formalCompletion.toScheme X K

/-- Restriction of global sections to the `n`-th infinitesimal fibre factors through their
quotient by the corresponding power of the base ideal. -/
noncomputable def infinitesimalFiberSectionsQuotientMap (n : ℕ) :
    (Γ(M, ⊤) ⧸ (J ^ (n + 1) • ⊤ : Submodule R Γ(M, ⊤))) →+
      (M.formalSectionsTower K).obj n := by
  let g := ι n
  let S := R ⧸ J ^ (n + 1)
  let Y := (X.formalCompletion K).X n
  letI : Y.Over (Spec (.of S)) := ⟨((pX).infinitesimalFiberToSpec J).app n⟩
  have sq : CommSq g (Y ↘ Spec (.of S)) pX (Spec.algebraMap R S) := by
    have h := ((pX).isPullback_infinitesimalFiberToSpec J n).w
    rw [AdicThickeningSystem.spfToSpec_app] at h
    exact ⟨h⟩
  let U := g ⁻¹ᵁ ⊤
  let N := Γ((pullback g).obj M, U)
  letI : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
  letI : Algebra S Γ(Y, U) := Y.algebraOfOver S U
  letI : Module S N := sectionsBaseModule S ((pullback g).obj M) U
  letI : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) :=
    .of_algebraMap_smul fun r s ↦ (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
      R X M r s).symm
  have : IsScalarTower S Γ(Y, U) N := isScalarTower_sectionsBaseModule S ((pullback g).obj M) U
  have hI : J ^ (n + 1) ≤ Module.annihilator R N :=
    (Module.isTorsionBySet_iff_subset_annihilator R N).mp
      ((J ^ (n + 1)).isTorsionBySet_of_isScalarTower N)
  exact ((TauCeti.linearMapQuotientSMulTopEquiv R Γ(M, ⊤) hI).symm
    (g.pullbackSectionsBaseLinear M ⊤ sq)).toAddMonoidHom

/-- The finite-level quotient map sends the class of a section to its restriction to the fibre. -/
@[simp]
theorem infinitesimalFiberSectionsQuotientMap_mk (n : ℕ) (s : Γ(M, ⊤)) :
    infinitesimalFiberSectionsQuotientMap M J n (Submodule.Quotient.mk s) =
      (M.toFormalSections K s).val n := by
  rw [coe_toFormalSections_apply, Hom.pullbackSectionsLE_top]
  dsimp only [infinitesimalFiberSectionsQuotientMap]
  -- The quotient equivalence carries local scalar instances for sections over the preimage of `⊤`.
  -- The goal uses sections over `⊤`, where instance search cannot recover these instances.
  erw [LinearMap.toAddMonoidHom_coe, TauCeti.linearMapQuotientSMulTopEquiv_symm_apply_mk]
  exact @Hom.pullbackSectionsBaseLinear_apply ..

private noncomputable def completedSectionsToFormalSectionsComponent (n : ℕ) :
    AdicCompletion J Γ(M, ⊤) →+ (M.formalSectionsTower K).obj n :=
  (infinitesimalFiberSectionsQuotientMap M J n).comp
    (AdicCompletion.eval J Γ(M, ⊤) (n + 1)).toAddMonoidHom

private theorem infinitesimalFiberSectionsQuotientMap_compatible (n : ℕ)
    (x : AdicCompletion J Γ(M, ⊤)) :
    (M.formalSectionsTower K).map n
      (infinitesimalFiberSectionsQuotientMap M J (n + 1) (x.val (n + 2))) =
        infinitesimalFiberSectionsQuotientMap M J n (x.val (n + 1)) := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 2))
  have hn := AdicCompletion.val_eq_mk_of_le J (Nat.le_succ (n + 1)) hs.symm
  rw [hn, ← hs, infinitesimalFiberSectionsQuotientMap_mk, infinitesimalFiberSectionsQuotientMap_mk]
  exact (M.formalSectionsTower K).mem_lim.mp (M.toFormalSections K s).property n

/-- The canonical degree-zero comparison from the adic completion of global sections
to compatible sections on the infinitesimal fibres. Its `n`-th component reduces
a completed section modulo `J ^ (n + 1)` and restricts the result to the fibre. -/
noncomputable def completedSectionsToFormalSections :
    AdicCompletion J Γ(M, ⊤) →+ M.formalSections K := by
  let T := M.formalSectionsTower K
  exact T.limLift (completedSectionsToFormalSectionsComponent M J)
    (infinitesimalFiberSectionsQuotientMap_compatible M J)

/-- At level `n`, the completed comparison reduces a section modulo `J ^ (n + 1)`
and applies the quotient-to-fibre map. -/
@[simp]
theorem completedSectionsToFormalSections_apply (x : AdicCompletion J Γ(M, ⊤)) (n : ℕ) :
    (M.completedSectionsToFormalSections J x).val n =
      M.infinitesimalFiberSectionsQuotientMap J n (AdicCompletion.eval J Γ(M, ⊤) (n + 1) x) := by
  let T := M.formalSectionsTower K
  have h : (M.completedSectionsToFormalSections J x).val n =
      completedSectionsToFormalSectionsComponent M J n x :=
    T.coe_limLift_apply (completedSectionsToFormalSectionsComponent M J)
      (infinitesimalFiberSectionsQuotientMap_compatible M J) x n
  exact h

/-- If a global section represents a completed section modulo `J ^ (n + 1)`, their
images on the `n`-th infinitesimal fibre agree. -/
theorem completedSectionsToFormalSections_apply_of_eval_eq (x : AdicCompletion J Γ(M, ⊤))
    (n : ℕ) (s : Γ(M, ⊤)) (hs : AdicCompletion.eval J Γ(M, ⊤) (n + 1) x =
      Submodule.Quotient.mk s) :
    (M.completedSectionsToFormalSections J x).val n = (M.toFormalSections K s).val n := by
  rw [completedSectionsToFormalSections_apply, hs, infinitesimalFiberSectionsQuotientMap_mk]

/-- The comparison sends an ambient section to its compatible restrictions. -/
@[simp]
theorem completedSectionsToFormalSections_of (s : Γ(M, ⊤)) :
    M.completedSectionsToFormalSections J (AdicCompletion.of J Γ(M, ⊤) s) =
      M.toFormalSections K s :=
  Tower.lim_ext _ fun n ↦ M.completedSectionsToFormalSections_apply_of_eval_eq J _ n s
    (AdicCompletion.eval_of J Γ(M, ⊤) (n + 1) s)

variable {M} in
/-- The degree-zero comparison from completed global sections to formal sections is natural in
the sheaf of modules. -/
@[simp]
theorem limMap_formalSectionsTowerMap_completedSectionsToFormalSections
    {N : X.Modules} (φ : M ⟶ N) (x : AdicCompletion J Γ(M, ⊤)) :
    letI := LinearMap.CompatibleSMul.of_compHom
      (base_smul_globalSections R X M) (base_smul_globalSections R X N)
    let f := (φ.appₗ ⊤).restrictScalars R
    (formalSectionsTowerMap K φ).limMap (M.completedSectionsToFormalSections J x) =
      N.completedSectionsToFormalSections J (AdicCompletion.map J f x) := by
  intro f
  refine Tower.lim_ext _ fun n ↦ ?_
  obtain ⟨s, hs⟩ :=
    Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J Γ(M, ⊤) (n + 1) x)
  have hfs : f s = φ.app ⊤ s := by
    simp only [f, LinearMap.restrictScalars_apply, Hom.appₗ_apply]
  have hφ : AdicCompletion.eval J Γ(N, ⊤) (n + 1) (AdicCompletion.map J f x) =
      Submodule.Quotient.mk (φ.app ⊤ s) := by
    rw [AdicCompletion.eval_apply, AdicCompletion.map_val_apply, ← AdicCompletion.eval_apply,
      ← hs, LinearMap.reduceModIdeal_apply, hfs]
  rw [Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply,
    M.completedSectionsToFormalSections_apply_of_eval_eq J x n s hs.symm,
    N.completedSectionsToFormalSections_apply_of_eval_eq J _ n _ hφ,
    ← limMap_formalSectionsTowerMap_toFormalSections K φ s,
    Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply]

end AlgebraicGeometry.Scheme.Modules
