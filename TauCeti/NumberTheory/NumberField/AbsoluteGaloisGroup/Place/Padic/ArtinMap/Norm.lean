/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap.Norm
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension

/-!
# Norm functoriality in the decomposition group

Let `E ⊆ F ⊆ Ω` be number fields inside an algebraically closed field `Ω`, and let
`e : Ω →+* ℚ_pᵃˡᵍ`. Write `v` and `w` for the places of `E` and `F` induced by `e`, and `A` for
the place of `Ω` pulled back from `ℚ_pᵃˡᵍ`. If `t` in the decomposition group of `A` over `F`
represents the local Artin symbol of `y ∈ F_wˣ`, then its restriction to the decomposition group
over `E` represents the local Artin symbol of `N_{F_w/E_v} y`.

## Main results

* `TauCeti.PadicAlgCl.geometricArtinMapAt_norm`

Adapted from the use of `localArtin_localNorm` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain NumberField ValuativeRel
open scoped AdicCompletionExtension

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable (E F : Type) {Ω : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
  [Field Ω] [Algebra E F] [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω]
  [Normal E Ω] [Normal F Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
  (e : Ω →+* PadicAlgCl p)

local notation "v" => RingHom.padicPrime (RingHom.comp e (algebraMap E Ω)) p
local notation "w" => RingHom.padicPrime (RingHom.comp e (algebraMap F Ω)) p
local notation "Eᵥ" => HeightOneSpectrum.adicCompletion E v
local notation "F𝓌" => HeightOneSpectrum.adicCompletion F w
local notation "A" => ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e

omit [Normal E Ω] [Normal F Ω] [IsAlgClosed Ω] in
/-- The identifications of `E_vᵃˡᵍ` and `F_wᵃˡᵍ` with `ℚ_pᵃˡᵍ` agree on `E_v`. -/
private theorem algebraicClosureEquiv_symm_algebraicClosureEquiv_algebraMap (x : Eᵥ) :
    (algebraicClosureEquiv E e).symm (algebraicClosureEquiv F e
      (algebraMap F𝓌 (AlgebraicClosure F𝓌) (algebraMap Eᵥ F𝓌 x))) =
      algebraMap Eᵥ (AlgebraicClosure Eᵥ) x := by
  rw [AlgEquiv.symm_apply_eq, algebraicClosureEquiv_algebraMap, algebraicClosureEquiv_algebraMap,
    HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
  exact e.adicCompletionAlgHom_adicCompletionExtension p x

omit [NumberField E] [NumberField F] in
/-- Restricting scalars from `F` to `E` does not change the automorphism of `ℚ_pᵃˡᵍ` attached to
an element of the decomposition group. -/
private theorem decompositionSubgroupEquiv_decompositionSubgroupRestrictScalars
    (t : ValuationSubring.decompositionSubgroup F A) :
    ⇑(decompositionSubgroupEquiv E e (ValuationSubring.decompositionSubgroupRestrictScalars E A t) :
      PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      ⇑(decompositionSubgroupEquiv F e t : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  (e.denseRange_padicAlgCl).equalizer (AlgEquiv.continuous_padicAlgCl _)
    (AlgEquiv.continuous_padicAlgCl _) (funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, decompositionSubgroupEquiv_apply_apply,
        decompositionSubgroupEquiv_apply_apply,
        ValuationSubring.coe_decompositionSubgroupRestrictScalars_apply,
        AlgEquiv.restrictScalars_apply])

/-- The elements of `G_{E_v}` and `G_{F_w}` corresponding to `t` and to its restriction to `E`
are intertwined by the identification `F_wᵃˡᵍ ≃ ℚ_pᵃˡᵍ ≃ E_vᵃˡᵍ`. -/
private theorem absoluteGaloisGroupEquivDecompositionSubgroup_symm_intertwines
    (t : ValuationSubring.decompositionSubgroup F A) (z : AlgebraicClosure F𝓌) :
    DFunLike.coe (F := AlgebraicClosure Eᵥ ≃ₐ[Eᵥ] AlgebraicClosure Eᵥ)
        ((absoluteGaloisGroupEquivDecompositionSubgroup E e).symm
          (ValuationSubring.decompositionSubgroupRestrictScalars E A t))
        ((algebraicClosureEquiv E e).symm (algebraicClosureEquiv F e z)) =
      (algebraicClosureEquiv E e).symm (algebraicClosureEquiv F e
        (DFunLike.coe (F := AlgebraicClosure F𝓌 ≃ₐ[F𝓌] AlgebraicClosure F𝓌)
          ((absoluteGaloisGroupEquivDecompositionSubgroup F e).symm t) z)) := by
  set s := ValuationSubring.decompositionSubgroupRestrictScalars E A t
  set σ := (absoluteGaloisGroupEquivDecompositionSubgroup E e).symm s
  set τ := (absoluteGaloisGroupEquivDecompositionSubgroup F e).symm t
  rw [AlgEquiv.eq_symm_apply]
  calc
    _ = (decompositionSubgroupEquiv E e s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
        (algebraicClosureEquiv F e z) := by
      rw [← (absoluteGaloisGroupEquivDecompositionSubgroup E e).apply_symm_apply s,
        coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
      exact (AlgEquiv.restrictScalarsAutCongr_apply_apply _ _ σ _).symm
    _ = (decompositionSubgroupEquiv F e t : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
        (algebraicClosureEquiv F e z) :=
      congrFun (decompositionSubgroupEquiv_decompositionSubgroupRestrictScalars E F e t) _
    _ = _ := by
      rw [← (absoluteGaloisGroupEquivDecompositionSubgroup F e).apply_symm_apply t,
        coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
      exact (AlgEquiv.restrictScalarsAutCongr_apply_apply _ _ τ _).trans
        (congrArg (fun x ↦ algebraicClosureEquiv F e
          (DFunLike.coe (F := AlgebraicClosure F𝓌 ≃ₐ[F𝓌] AlgebraicClosure F𝓌) τ x))
          (AlgEquiv.symm_apply_apply _ z))

/-- **Norm functoriality of the local Artin map at a place of `Ω`.** If `t` in the decomposition
group of `A` over `F` represents the local Artin symbol of `y ∈ F_wˣ`, then its restriction to
the decomposition group over `E` represents the local Artin symbol of `N_{F_w/E_v} y`. -/
theorem geometricArtinMapAt_norm (y : F𝓌ˣ) (t : ValuationSubring.decompositionSubgroup F A)
    (ht : geometricArtinMapAt F e y = (t : TopologicalAbelianization _)) :
    geometricArtinMapAt E e (Algebra.normUnits Eᵥ y) =
      (ValuationSubring.decompositionSubgroupRestrictScalars E A t :
        TopologicalAbelianization _) := by
  -- Pass to the absolute Galois groups of the completions, identify their algebraic closures
  -- through `ℚ_pᵃˡᵍ`, and apply local norm functoriality.
  set jE := absoluteGaloisGroupEquivDecompositionSubgroup E e
  set jF := absoluteGaloisGroupEquivDecompositionSubgroup F e
  have hy : (jF.symm t : Field.absoluteGaloisGroupAbelianization F𝓌) =
      ClassFieldTheory.geometricArtinMap F𝓌 y :=
    (geometricArtinMapAt_eq_mk_iff F e).1 (by rwa [jF.apply_symm_apply])
  rw [geometricArtinMapAt_eq_mk E e (ClassFieldTheory.geometricArtinMap_norm_of_intertwines Eᵥ F𝓌
    ((algebraicClosureEquiv F e).toRingEquiv.trans (algebraicClosureEquiv E e).toRingEquiv.symm)
    (algebraicClosureEquiv_symm_algebraicClosureEquiv_algebraMap E F e) y (jF.symm t)
    (jE.symm (ValuationSubring.decompositionSubgroupRestrictScalars E A t))
    (absoluteGaloisGroupEquivDecompositionSubgroup_symm_intertwines E F e t) hy),
    jE.apply_symm_apply]

end TauCeti.PadicAlgCl
