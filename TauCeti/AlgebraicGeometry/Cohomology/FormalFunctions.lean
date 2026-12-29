/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.ModuleSections
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient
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

@[simp]
private theorem infinitesimalFiberSectionsQuotientMap_mk (n : ℕ) (s : Γ(M, ⊤)) :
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

/-- If a global section represents a completed section modulo `J ^ (n + 1)`, their
images on the `n`-th infinitesimal fibre agree. -/
theorem completedSectionsToFormalSections_apply_of_eval_eq (x : AdicCompletion J Γ(M, ⊤))
    (n : ℕ) (s : Γ(M, ⊤)) (hs : AdicCompletion.eval J Γ(M, ⊤) (n + 1) x =
      Submodule.Quotient.mk s) :
    (M.completedSectionsToFormalSections J x).val n = (M.toFormalSections K s).val n := by
  let T := M.formalSectionsTower K
  have h : (M.completedSectionsToFormalSections J x).val n =
      completedSectionsToFormalSectionsComponent M J n x :=
    T.coe_limLift_apply (completedSectionsToFormalSectionsComponent M J)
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

variable {M} in
/-- The degree-zero comparison from completed global sections to formal sections is natural in
the sheaf of modules. -/
@[simp]
theorem limMap_formalSectionsTowerMap_completedSectionsToFormalSections
    {N : X.Modules} (φ : M ⟶ N) (x : AdicCompletion J Γ(M, ⊤)) :
    let f := (globalSectionsLinearEquivSectionsBaseTop R N).symm.toLinearMap ∘ₗ
      ((globalSectionsBaseFunctor R X).map φ).hom ∘ₗ
      (globalSectionsLinearEquivSectionsBaseTop R M).toLinearMap
    (formalSectionsTowerMap K φ).limMap (M.completedSectionsToFormalSections J x) =
      N.completedSectionsToFormalSections J (AdicCompletion.map J f x) := by
  intro f
  refine Tower.lim_ext _ fun n ↦ ?_
  obtain ⟨s, hs⟩ :=
    Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J Γ(M, ⊤) (n + 1) x)
  have hfs : f s = φ.app ⊤ s := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      globalSectionsLinearEquivSectionsBaseTop_apply,
      globalSectionsLinearEquivSectionsBaseTop_symm_apply, globalSectionsBaseFunctor,
      Functor.comp_map, evaluation_obj_map]
    exact sectionsBasePresheafFunctor_map_app_hom_apply R φ (op ⊤) s
  have hφ : AdicCompletion.eval J Γ(N, ⊤) (n + 1) (AdicCompletion.map J f x) =
      Submodule.Quotient.mk (φ.app ⊤ s) := by
    rw [AdicCompletion.eval_apply, AdicCompletion.map_val_apply, ← AdicCompletion.eval_apply,
      ← hs, LinearMap.reduceModIdeal_apply, hfs]
  rw [Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply,
    M.completedSectionsToFormalSections_apply_of_eval_eq J x n s hs.symm,
    N.completedSectionsToFormalSections_apply_of_eval_eq J _ n _ hφ,
    ← limMap_formalSectionsTowerMap_toFormalSections K φ s,
    Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply]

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

/-- For a coherent module on a proper scheme over a Noetherian affine base, the degree-zero
comparison is injective. A completed section is zero if its restriction to every infinitesimal
fibre is zero. -/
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
    pullbackSections_toScheme_pullbackSections_eq_zero M g _ _ hL n s hz.symm
  exact (pullbackSections_completedSection_eq_of_eval_eq M J N e n x s hs).trans
    ((congrArg (iY.pullbackSections N ⊤) (he s)).trans hc)

end NoetherianBase

end Comparison

end AlgebraicGeometry.Scheme.Modules
