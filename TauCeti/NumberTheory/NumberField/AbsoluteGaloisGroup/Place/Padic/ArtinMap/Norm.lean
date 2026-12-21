/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.RingTheory.Norm.Units
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# Norm compatibility of the local Artin maps at a place of an algebraic closure

Let `L/K` be a finite extension of number fields inside `Ω`, an algebraically closed normal
extension of both, and let `e : Ω →+* ℚ_pᵃˡᵍ` be an embedding, inducing the place
`A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω` and the places `u` of `L` and `v` of `K` below it. Then `u` lies over
`v` (`RingHom.liesOver_padicPrime_comp_algebraMap`), so the completion `L_u` is a finite
extension of `K_v` (in the `AdicCompletionExtension` scope). The decomposition group of `A` over
`L` is `D_A ∩ G_L`, included in the decomposition group `D_A` of `A` over `K` by
`ValuationSubring.decompositionSubgroupRestrictScalars`.

The local Artin maps `Art^L_A` and `Art^K_A` at `A` (`TauCeti.PadicAlgCl.geometricArtinMapAt`)
are compatible with the local norm:

```text
Art^L_A(y) = class of g ∈ D_A ∩ G_L   ⟹   Art^K_A(N_{L_u/K_v} y) = class of g in D_A^ab.
```

The extensions of `e` to `L_u` and to `K_v` are compatible
(`TauCeti.PadicAlgCl.adicCompletionAlgHom_algebraMap_adicCompletion`), so the two identifications
of `ℚ_pᵃˡᵍ` with the algebraic closures of `L_u` and of `K_v` combine into an isomorphism
`AlgebraicClosure L_u ≃ AlgebraicClosure K_v` extending an embedding of `L_u` over `K_v`, along
which the local norm functoriality `TauCeti.ClassFieldTheory.geometricArtinMap_norm_of_semiconj`
applies.

## Main definitions

* `ValuationSubring.decompositionSubgroupRestrictScalars`: for a tower `K ⊆ L ⊆ Ω` and a valuation
  subring `A` of `Ω`, the inclusion of the decomposition group of `A` over `L` in that over `K`.

## Main results

* `ValuationSubring.continuous_decompositionSubgroupRestrictScalars`: that inclusion is continuous.
* `TauCeti.PadicAlgCl.adicCompletionAlgHom_algebraMap_adicCompletion`: the extension of `e` to
  `L_u` restricts to the extension of `e` to `K_v`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits`: if `Art^L_A(y)` is the class of
  `g ∈ D_A ∩ G_L`, then `Art^K_A(N_{L_u/K_v} y)` is the class of the image of `g` in `D_A^ab`.

## Provenance

The norm compatibility is the counterpart, for Tau Ceti's geometric local Artin map at a place,
of the first field of `New.IsNormCompatible`, proved there as `New.IsPlaceOver.localArtin_localNorm`
through `New.IsPlaceOver.localArtin_localNorm_eq_of_isCompletionEmb`, in
`grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The proof here is new: it transports
`TauCeti.ClassFieldTheory.geometricArtinMap_norm` along
`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl
open scoped AdicCompletionExtension

namespace ValuationSubring

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω]
  [IsScalarTower K L Ω] (A : ValuationSubring Ω)

/-- **Decomposition groups in a tower.** For fields `K ⊆ L ⊆ Ω` and a valuation subring `A` of `Ω`,
the inclusion of the decomposition group of `A` over `L` in that over `K`, by restriction of
scalars. -/
@[expose] def decompositionSubgroupRestrictScalars :
    A.decompositionSubgroup L →* A.decompositionSubgroup K :=
  ((AlgEquiv.restrictScalarsHom K).comp (A.decompositionSubgroup L).subtype).codRestrict _ fun g ↦
    (restrictScalars_mem_decompositionSubgroup_iff (K := K) A (g : Ω ≃ₐ[L] Ω)).mpr g.property

/-- The image of `g` under `decompositionSubgroupRestrictScalars` is `g` read over `K`. -/
@[simp]
theorem coe_decompositionSubgroupRestrictScalars (g : A.decompositionSubgroup L) :
    (A.decompositionSubgroupRestrictScalars (K := K) g : Ω ≃ₐ[K] Ω) =
      (g : Ω ≃ₐ[L] Ω).restrictScalars K :=
  rfl

/-- The inclusion of decomposition groups in a tower is continuous for the Krull topologies. -/
theorem continuous_decompositionSubgroupRestrictScalars :
    Continuous (A.decompositionSubgroupRestrictScalars (K := K) (L := L)) :=
  continuous_induced_rng.mpr
    (((AlgEquiv.continuous_restrictScalarsHom K L Ω).comp continuous_subtypeVal).congr fun g ↦
      (A.coe_decompositionSubgroupRestrictScalars (K := K) g).symm)

end ValuationSubring

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

local notation "Lᵤ" =>
  HeightOneSpectrum.adicCompletion L (RingHom.padicPrime (RingHom.comp e (algebraMap L Ω)) p)

-- Not `@[simp]`: `algebraMap_adicCompletionExtensionAlgebra` already simplifies the left-hand side
/-- The extension of `e` to `L_u` restricts to the extension of `e` to `K_v`. -/
theorem adicCompletionAlgHom_algebraMap_adicCompletion (x : Kᵥ) :
    (e.comp (algebraMap L Ω)).adicCompletionAlgHom p (algebraMap Kᵥ Lᵤ x) =
      (e.comp (algebraMap K Ω)).adicCompletionAlgHom p x := by
  have h := (e.comp (algebraMap K Ω)).eq_adicCompletionExtension_of_continuous p
    (f := ((e.comp (algebraMap L Ω)).adicCompletionAlgHom p).toRingHom.comp (algebraMap Kᵥ Lᵤ))
    (((e.comp (algebraMap L Ω)).continuous_adicCompletionAlgHom p).comp
      (continuous_algebraMap Kᵥ Lᵤ)) fun y ↦ by
      have hy : (y : Kᵥ) = algebraMap K Kᵥ y := by
        rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self_apply]
      rw [RingHom.comp_apply, hy, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply K L Lᵤ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.adicCompletionAlgHom_algebraMap, RingHom.comp_apply, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply]
  exact (DFunLike.congr_fun h x).trans (congrFun (RingHom.coe_adicCompletionAlgHom _ p) x).symm

/-- The isomorphism `ι_K⁻¹ ∘ ι_L : AlgebraicClosure L_u ≃ AlgebraicClosure K_v` composed of the
identifications of both algebraic closures with `ℚ_pᵃˡᵍ`. -/
private abbrev algebraicClosureRingEquiv : AlgebraicClosure Lᵤ ≃+* AlgebraicClosure Kᵥ :=
  (algebraicClosureEquiv L e).toRingEquiv.trans (algebraicClosureEquiv K e).symm.toRingEquiv

/-- `algebraicClosureRingEquiv K L e` is the identity on `K_v`, embedded in both algebraic closures
through `L_u` and directly. -/
private theorem algebraicClosureRingEquiv_algebraMap_algebraMap (c : Kᵥ) :
    algebraicClosureRingEquiv K L e (algebraMap Lᵤ (AlgebraicClosure Lᵤ) (algebraMap Kᵥ Lᵤ c)) =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) c := by
  rw [RingEquiv.trans_apply]
  refine (algebraicClosureEquiv K e).symm_apply_eq.mpr
    ((algebraicClosureEquiv_algebraMap L e _).trans ?_)
  rw [adicCompletionAlgHom_algebraMap_adicCompletion, algebraicClosureEquiv_algebraMap]

/-- The `K_v`-embedding of `L_u` in the separable closure of `K_v` given by
`algebraicClosureRingEquiv K L e`. -/
private def adicCompletionEmbedding : Lᵤ →ₐ[Kᵥ] SeparableClosure Kᵥ where
  toFun x := ⟨algebraicClosureRingEquiv K L e (algebraMap Lᵤ _ x),
    mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable Kᵥ _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (algebraicClosureRingEquiv_algebraMap_algebraMap K L e c)

variable [Normal K Ω] [Normal L Ω] [IsAlgClosed Ω]

/-- **Norm compatibility of the local Artin maps at a place of `Ω`.** If `Art^L_A(y)` is the class
of `g` in the decomposition group `D_A ∩ G_L` of `A` over `L`, then `Art^K_A(N_{L_u/K_v} y)` is the
class of `g`, read in the decomposition group `D_A` of `A` over `K`. The hypothesis
`[Normal L Ω]` follows from `[Normal K Ω]` (`Normal.tower_top_of_normal`). -/
theorem geometricArtinMapAt_normUnits {y : (Lᵤ)ˣ}
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup L}
    (hy : geometricArtinMapAt L e y = (g : TopologicalAbelianization _)) :
    geometricArtinMapAt K e (Algebra.normUnits Kᵥ y) =
      (((integerValuationSubring p).comap e).decompositionSubgroupRestrictScalars (K := K) g :
        TopologicalAbelianization _) := by
  set res :=
    ((integerValuationSubring p).comap e).decompositionSubgroupRestrictScalars (K := K) (L := L)
  have hres : Continuous res := ValuationSubring.continuous_decompositionSubgroupRestrictScalars _
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.geometricArtinMap Lᵤ y)
  set ψ := algebraicClosureRingEquiv K L e
  -- `τ' = ψ ∘ τ ∘ ψ⁻¹ ∈ G_{K_v}` represents the symbol of the norm
  let τ' : Field.absoluteGaloisGroup Kᵥ :=
    AlgEquiv.ofCommutes (ψ.symm.trans (τ.toRingEquiv.trans ψ)) fun c ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
        ψ.symm_apply_eq.mpr (algebraicClosureRingEquiv_algebraMap_algebraMap K L e c).symm]
      exact (congrArg ψ (τ.commutes _)).trans
        (algebraicClosureRingEquiv_algebraMap_algebraMap K L e c)
  have hN := ClassFieldTheory.geometricArtinMap_norm_of_semiconj Lᵤ
    (adicCompletionEmbedding K L e) ψ (fun _ ↦ rfl) y τ τ' (fun z ↦ by simp [τ']) hτ
  -- the images of `τ'` and `τ` in `D_A` act on `Ω` in the same way
  have hj : absoluteGaloisGroupEquivDecompositionSubgroup K e τ' =
      res (absoluteGaloisGroupEquivDecompositionSubgroup L e τ) := by
    refine Subtype.ext (AlgEquiv.ext fun x ↦ e.injective ?_)
    have hx : ((res (absoluteGaloisGroupEquivDecompositionSubgroup L e τ) :
        Ω ≃ₐ[K] Ω)) x = (absoluteGaloisGroupEquivDecompositionSubgroup L e τ : Ω ≃ₐ[L] Ω) x :=
      rfl
    rw [apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply, hx]
    refine Eq.trans ?_ (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply L e τ x).symm
    have h : ψ.symm ((algebraicClosureEquiv K e).symm (e x)) =
        (algebraicClosureEquiv L e).symm (e x) := by
      simp [ψ]
    exact (congrArg (fun w ↦ algebraicClosureEquiv K e (ψ (τ.toRingEquiv w))) h).trans
      ((algebraicClosureEquiv K e).apply_symm_apply _)
  rw [geometricArtinMapAt_eq_mk K e hN, hj, ← TopologicalAbelianization.map_mk res hres,
    ← geometricArtinMapAt_eq_mk L e hτ, hy, TopologicalAbelianization.map_mk]

end TauCeti.PadicAlgCl
