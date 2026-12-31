/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CompletedModuleSections
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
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
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.ModuleSections` for section detection
  on thickenings and the sources of the separation argument.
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
  have hm : x ≡ AdicCompletion.of J Γ(M, ⊤) s
      [SMOD (Jhat ^ (n + 1) • ⊤ : Submodule Rhat (AdicCompletion J Γ(M, ⊤)))] := by
    rw [← SModEq.restrictScalars R, ← Ideal.map_pow, Ideal.smul_restrictScalars]
    exact J.fg_of_isNoetherianRing.smodEq_of_eval_eq Γ(M, ⊤) hs.symm
  have hq := congrArg (LinearMap.reduceModIdeal (Jhat ^ (n + 1)) e.toLinearMap) (SModEq.def.mp hm)
  simp only [LinearMap.reduceModIdeal_apply, LinearEquiv.coe_toLinearMap] at hq
  have h := congrArg (infinitesimalFiberSectionsQuotientMap N Jhat n) hq
  rw [infinitesimalFiberSectionsQuotientMap_mk, infinitesimalFiberSectionsQuotientMap_mk,
    coe_toFormalSections_apply, coe_toFormalSections_apply, Hom.pullbackSectionsLE_top,
    Hom.pullbackSectionsLE_top] at h
  exact h

/-- For a quasi-coherent module with finite global sections on a quasi-compact, quasi-separated
scheme over a Noetherian affine base, the completion of global sections is canonically linearly
equivalent to global sections after base change to the completed ring. -/
noncomputable def completedSectionsBaseChangeLinearEquiv
    [CompactSpace X] [QuasiSeparatedSpace X] [M.IsQuasicoherent] [Module.Finite R Γ(M, ⊤)] :
    letI : (Yhat).Over (Spec (.of Rhat)) := ⟨pY⟩
    AdicCompletion J Γ(M, ⊤) ≃ₗ[Rhat] Γ((pullback g).obj M, ⊤) := by
  let : (Yhat).Over (Spec (.of Rhat)) := ⟨pY⟩
  have H : IsPullback g (Yhat ↘ Spec (.of Rhat)) pX fhat :=
    IsPullback.of_hasPullback _ _
  have h := bijective_cohomologyBaseChange_zero H M
  exact
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian J Γ(M, ⊤)).symm.trans
      (globalSectionsBaseChangeLinearEquiv H.toCommSq M h)

/-- Under the completed-base equivalence, an ambient section maps to its pullback. -/
@[simp]
theorem completedSectionsBaseChangeLinearEquiv_of
    [CompactSpace X] [QuasiSeparatedSpace X] [M.IsQuasicoherent] [Module.Finite R Γ(M, ⊤)]
    (s : Γ(M, ⊤)) :
    (M.completedSectionsBaseChangeLinearEquiv J) (AdicCompletion.of J Γ(M, ⊤) s) =
      (g).pullbackSections M ⊤ s := by
  dsimp only [completedSectionsBaseChangeLinearEquiv, LinearEquiv.trans_apply]
  rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of,
    globalSectionsBaseChangeLinearEquiv_one_tmul]

/-- For a coherent module on a proper scheme over a Noetherian affine base, the degree-zero
comparison is injective. A completed section is zero if its restriction to every infinitesimal
fibre is zero. -/
theorem completedSectionsToFormalSections_injective
    [IsProper pX] [M.IsFinitePresentation] :
    Function.Injective (M.completedSectionsToFormalSections J) := by
  let : (Yhat).Over (Spec (.of Rhat)) := ⟨pY⟩
  let N := (pullback g).obj M
  have : N.IsFinitePresentation := isFinitePresentation_pullback g M
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated pX
  have : Module.Finite R Γ(M, ⊤) :=
    have := finite_cohomology_of_isProper R M 0
    Module.Finite.of_surjective _ (cohomologyZeroBaseLinearEquiv R X M).surjective
  let e := M.completedSectionsBaseChangeLinearEquiv J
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
    pullbackSections_toScheme_pullbackSections_eq_zero M g _ _ hL n s hz.symm
  exact (pullbackSections_completedSection_eq_of_eval_eq M J N e n x s hs).trans
    ((congrArg (iY.pullbackSections N ⊤)
      (M.completedSectionsBaseChangeLinearEquiv_of J s)).trans hc)

end AlgebraicGeometry.Scheme.Modules
