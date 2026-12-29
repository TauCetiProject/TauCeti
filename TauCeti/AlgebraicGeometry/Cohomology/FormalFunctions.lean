/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.ModuleSections
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Injectivity of the degree-zero formal functions comparison

For a scheme over an affine base, an ideal of the base defines a tower of infinitesimal fibres.
The canonical map from the adic completion of global sections of a module to the compatible
sections on these fibres is `Scheme.Modules.completedSectionsToFormalSections`. It is injective
for coherent modules on a proper scheme over a Noetherian affine base.

The separation argument on a locally Noetherian scheme uses Krull intersection at points of the
closed subscheme. Every point that specializes to one of these points has zero germ as well.
The proof for a proper scheme applies this separation after flat base change to the completed
base ring.

## References

* [Stacks, Theorem 30.20.5](https://stacks.math.columbia.edu/tag/02OC) for the comparison map.
* [Stacks, Lemma 52.28.2](https://stacks.math.columbia.edu/tag/0EL2) for the stalkwise use of
  Krull intersection. The argument extends the section detection for functions in
  `TauCeti.AlgebraicGeometry.AdicThickeningSystem.GlobalSections` to module sections.
* The completed-base separation argument adapts
  `Scheme.Hom.completionToInfinitesimalFiberSections_injective` in
  `TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections`, which draws on
  [QPainleve's ideal-sheaf completion
  file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Completion.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.CompactCoefficients

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Comparison

open IdealSheafData

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) (J : Ideal R)

local notation "pX" => (X ↘ Spec (CommRingCat.of R))
local notation "K" => comap (ofIdealSpec J) pX
local notation "ι" => formalCompletion.toScheme X K

/-- Restriction of global sections to the `n`-th infinitesimal fibre factors through their
quotient by the corresponding power of the base ideal. -/
private noncomputable def infinitesimalFiberSectionsQuotientMap (n : ℕ) :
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
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  letI : Algebra S Γ(Y, U) := ((Y.baseRingToStructurePresheaf S).app (op U)).hom.toAlgebra
  letI : Module S N := sectionsBaseModule S ((pullback g).obj M) U
  letI : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) :=
    .of_algebraMap_smul fun r s ↦ (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
      R X M r s).symm
  have : IsScalarTower S Γ(Y, U) N := .of_algebraMap_smul fun _ _ ↦ rfl
  refine ((J ^ (n + 1) • ⊤ : Submodule R Γ(M, ⊤)).liftQ
    (g.pullbackSectionsBaseLinear M ⊤ sq) (Submodule.smul_le.mpr ?_)).toAddMonoidHom
  intro r hr s _
  rw [LinearMap.mem_ker, Hom.pullbackSectionsBaseLinear_apply,
    base_smul_globalSections, LinearMap.map_smulₛₗ]
  have hz : (g.app ⊤).hom (baseRingToGlobalSections R X r) = 0 := by
    rw [baseRingToGlobalSections_apply]
    exact (pX).appTop_baseRingToGlobalSections_eq_zero_on_infinitesimalFiber J n hr
  rw [hz, zero_smul]

@[simp]
private theorem infinitesimalFiberSectionsQuotientMap_mk (n : ℕ) (s : Γ(M, ⊤)) :
    infinitesimalFiberSectionsQuotientMap M J n (Submodule.Quotient.mk s) =
      (M.toFormalSections K s).val n := by
  rw [coe_toFormalSections_apply, Hom.pullbackSectionsLE_top]
  dsimp only [infinitesimalFiberSectionsQuotientMap]
  erw [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply]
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
  let P := AdicCompletion J Γ(M, ⊤)
  exact @Tower.limLift T P inferInstance (completedSectionsToFormalSectionsComponent M J)
    (infinitesimalFiberSectionsQuotientMap_compatible M J)

/-- If a global section represents a completed section modulo `J ^ (n + 1)`, their
images on the `n`-th infinitesimal fibre agree. -/
theorem completedSectionsToFormalSections_apply_of_eval_eq (x : AdicCompletion J Γ(M, ⊤))
    (n : ℕ) (s : Γ(M, ⊤)) (hs : AdicCompletion.eval J Γ(M, ⊤) (n + 1) x =
      Submodule.Quotient.mk s) :
    (M.completedSectionsToFormalSections J x).val n = (M.toFormalSections K s).val n := by
  let T := M.formalSectionsTower K
  let P := AdicCompletion J Γ(M, ⊤)
  have h : (M.completedSectionsToFormalSections J x).val n =
      completedSectionsToFormalSectionsComponent M J n x :=
    @Tower.coe_limLift_apply T P inferInstance (completedSectionsToFormalSectionsComponent M J)
      (infinitesimalFiberSectionsQuotientMap_compatible M J) x n
  exact h.trans ((congrArg (infinitesimalFiberSectionsQuotientMap M J n) hs).trans
    (infinitesimalFiberSectionsQuotientMap_mk M J n s))

/-- The comparison sends an ambient section to its compatible restrictions. -/
@[simp]
theorem completedSectionsToFormalSections_of (s : Γ(M, ⊤)) :
    M.completedSectionsToFormalSections J (AdicCompletion.of J Γ(M, ⊤) s) =
      M.toFormalSections K s :=
  Tower.lim_ext _ fun n ↦ M.completedSectionsToFormalSections_apply_of_eval_eq J _ n s
    (AdicCompletion.eval_of J Γ(M, ⊤) (n + 1) s)

section NoetherianBase

variable [IsNoetherianRing R]

local notation "Rhat" => AdicCompletion J R
local notation "fhat" => Spec.algebraMap R Rhat
local notation "Yhat" => Limits.pullback pX fhat
local notation "g" => Limits.pullback.fst pX fhat
local notation "pY" => Limits.pullback.snd pX fhat
local notation "Jhat" => J.map (algebraMap R Rhat)

private theorem pullbackSections_completedSection_eq_of_eval_eq
    {Y : Scheme.{u}} [Y.Over (Spec (.of Rhat))] (N : Y.Modules)
    (e : AdicCompletion J Γ(M, ⊤) ≃ₗ[Rhat] Γ(N, ⊤)) (n : ℕ)
    (x : AdicCompletion J Γ(M, ⊤)) (s : Γ(M, ⊤))
    (hs : Submodule.Quotient.mk s = AdicCompletion.eval J Γ(M, ⊤) (n + 1) x) :
    let iY := formalCompletion.toScheme Y ((ofIdealSpec Jhat).comap (Y ↘ Spec (.of Rhat))) n
    iY.pullbackSections N ⊤ (e x) =
      iY.pullbackSections N ⊤ (e (AdicCompletion.of J Γ(M, ⊤) s)) := by
  dsimp only
  have hm : x - AdicCompletion.of J Γ(M, ⊤) s ∈
      J ^ (n + 1) • (⊤ : Submodule R (AdicCompletion J Γ(M, ⊤))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval J.fg_of_isNoetherianRing, LinearMap.mem_ker,
      map_sub, AdicCompletion.eval_of, Submodule.mkQ_apply, ← hs, sub_self]
  have hm' : x - AdicCompletion.of J Γ(M, ⊤) s ∈
      Jhat ^ (n + 1) • (⊤ : Submodule Rhat (AdicCompletion J Γ(M, ⊤))) := by
    rw [← Submodule.restrictScalars_mem R, ← Ideal.map_pow, Ideal.smul_restrictScalars]
    exact hm
  have he := Submodule.smul_top_le_comap_smul_top (Jhat ^ (n + 1)) e.toLinearMap hm'
  have hq := (Submodule.Quotient.eq (Jhat ^ (n + 1) •
    (⊤ : Submodule Rhat Γ(N, ⊤)))).mpr
    (show e x - e (AdicCompletion.of J Γ(M, ⊤) s) ∈
        Jhat ^ (n + 1) • (⊤ : Submodule Rhat Γ(N, ⊤)) by
      rw [← map_sub]
      exact he)
  have h := congrArg (infinitesimalFiberSectionsQuotientMap N Jhat n) hq
  rw [infinitesimalFiberSectionsQuotientMap_mk, infinitesimalFiberSectionsQuotientMap_mk,
    coe_toFormalSections_apply, coe_toFormalSections_apply, Hom.pullbackSectionsLE_top,
    Hom.pullbackSectionsLE_top] at h
  exact h

/-- For a coherent module on a proper scheme over a Noetherian affine base, the degree-zero
comparison is injective. Flat base change to the completed base identifies the source with the
global sections of the pulled-back module. -/
theorem completedSectionsToFormalSections_injective
    [IsProper pX] [M.IsFinitePresentation] :
    Function.Injective (M.completedSectionsToFormalSections J) := by
  -- Identify completed sections with sections over the completed base.
  let : (Yhat).Over (Spec (.of Rhat)) := ⟨pY⟩
  let N := (pullback g).obj M
  have : N.IsFinitePresentation := isFinitePresentation_pullback g M
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated pX
  have : Module.Finite R Γ(M, ⊤) :=
    have := finite_cohomology_of_isProper R M 0
    Module.Finite.of_surjective _ (cohomologyZeroBaseLinearEquiv R X M).surjective
  have H : IsPullback g (Yhat ↘ Spec (.of Rhat)) pX fhat :=
    IsPullback.of_hasPullback _ _
  have h := bijective_cohomologyBaseChange_zero H M
  let e : AdicCompletion J Γ(M, ⊤) ≃ₗ[Rhat] Γ(N, ⊤) :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J Γ(M, ⊤)).symm.trans
      (globalSectionsBaseChangeLinearEquiv H.toCommSq M h)
  have he (s : Γ(M, ⊤)) :
      e (AdicCompletion.of J Γ(M, ⊤) s) = (g).pullbackSections M ⊤ s := by
    dsimp only [e, LinearEquiv.trans_apply]
    rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of,
      globalSectionsBaseChangeLinearEquiv_one_tmul]
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ e.injective ?_
  rw [map_zero]
  have : IsAdicComplete Jhat Rhat := AdicCompletion.isAdicComplete_self J J.fg_of_isNoetherianRing
  have : IsLocallyNoetherian Yhat := LocallyOfFiniteType.isLocallyNoetherian pY
  apply (N.toFormalSections_injective_of_isClosedMap pY (pY).isClosedMap Jhat
    (IsAdicComplete.le_jacobson Jhat))
  apply Tower.lim_ext _
  intro n
  -- At each level an ambient representative of the completed section suffices.
  rw [coe_toFormalSections_apply, map_zero, Hom.pullbackSectionsLE_top]
  obtain ⟨s, hs⟩ :=
    Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J Γ(M, ⊤) (n + 1) x)
  have hz := M.completedSectionsToFormalSections_apply_of_eval_eq J x n s hs.symm
  rw [hx, AddSubgroup.coe_zero, Pi.zero_apply, coe_toFormalSections_apply,
    Hom.pullbackSectionsLE_top] at hz
  let iY := formalCompletion.toScheme Yhat ((ofIdealSpec Jhat).comap pY) n
  have hL : (K).comap g ≤ (ofIdealSpec Jhat).comap pY := by
    rw [← comap_comp, Limits.pullback.condition, comap_comp, comap_ofIdealSpec]
    exact le_rfl
  have hc : iY.pullbackSections N ⊤ ((g).pullbackSections M ⊤ s) = 0 :=
    pullbackSections_zero_on_thickening M g _ _ hL n s hz.symm
  exact (pullbackSections_completedSection_eq_of_eval_eq M J N e n x s hs).trans
    ((congrArg (iY.pullbackSections N ⊤) (he s)).trans hc)

end NoetherianBase

end Comparison

end AlgebraicGeometry.Scheme.Modules
