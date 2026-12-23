/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.Valuation.Ramification.Comap
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding

/-!
# Norm compatibility of the local Artin maps at a place of an algebraic closure

Let `L/K` be a finite extension of number fields inside `Ω`, an algebraically closed normal
extension of both, and let `e : Ω →+* ℚ_pᵃˡᵍ` be an embedding, inducing the place
`A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω` and the places `u` of `L` and `v` of `K` below it. Then `u` lies over
`v` (`RingHom.liesOver_padicPrime_comp_algebraMap`), so the completion `L_u` is a finite
extension of `K_v` (in the `AdicCompletionExtension` scope). The decomposition group of `A` over
`L` is `D_A ∩ G_L`, included in the decomposition group `D_A` of `A` over `K` by
`ValuationSubring.decompositionSubgroupRestrictScalars`, which is continuous for the Krull
topologies.

The local Artin maps `Art^L_A` and `Art^K_A` at `A` (`TauCeti.PadicAlgCl.geometricArtinMapAt`)
are compatible with the local norm:

```text
Art^L_A(y) = class of g ∈ D_A ∩ G_L   ⟹   Art^K_A(N_{L_u/K_v} y) = class of g in D_A^ab.
```

The extensions of `e` to `L_u` and to `K_v` are compatible
(`RingHom.adicCompletionAlgHom_algebraMap_adicCompletion`), so the two identifications of
`ℚ_pᵃˡᵍ` with the algebraic closures of `L_u` and of `K_v` combine into a `K_v`-isomorphism
`AlgebraicClosure L_u ≃ AlgebraicClosure K_v`, which restricts to an embedding of `L_u`, along
which the local norm functoriality `TauCeti.ClassFieldTheory.geometricArtinMap_norm_of_semiconj`
applies.

## Main results

* `ValuationSubring.continuous_decompositionSubgroupRestrictScalars`: the inclusion
  `ValuationSubring.decompositionSubgroupRestrictScalars` of decomposition groups in a tower is
  continuous.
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

/-- The `K_v`-isomorphism `ι_K⁻¹ ∘ ι_L : AlgebraicClosure L_u ≃ AlgebraicClosure K_v` composed of
the identifications of both algebraic closures with `ℚ_pᵃˡᵍ`. -/
private def algebraicClosureAlgEquiv : AlgebraicClosure Lᵤ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ :=
  AlgEquiv.ofCommutes
    ((algebraicClosureEquiv L e).toRingEquiv.trans (algebraicClosureEquiv K e).symm.toRingEquiv)
    fun c ↦ by
      rw [IsScalarTower.algebraMap_apply Kᵥ Lᵤ (AlgebraicClosure Lᵤ), RingEquiv.trans_apply]
      refine (algebraicClosureEquiv K e).symm_apply_eq.mpr
        ((algebraicClosureEquiv_algebraMap L e _).trans ?_)
      rw [RingHom.adicCompletionAlgHom_algebraMap_adicCompletion, algebraicClosureEquiv_algebraMap]

/-- The inverse of `algebraicClosureAlgEquiv K L e` is `ι_L⁻¹ ∘ ι_K`. -/
private theorem algebraicClosureAlgEquiv_symm_apply (x : AlgebraicClosure Kᵥ) :
    (algebraicClosureAlgEquiv K L e).symm x =
      (algebraicClosureEquiv L e).symm (algebraicClosureEquiv K e x) :=
  rfl

/-- The `K_v`-embedding of `L_u` in the separable closure of `K_v` given by
`algebraicClosureAlgEquiv K L e`. -/
private def adicCompletionEmbedding : Lᵤ →ₐ[Kᵥ] SeparableClosure Kᵥ :=
  ((algebraicClosureAlgEquiv K L e).toAlgHom.comp
      (IsScalarTower.toAlgHom Kᵥ Lᵤ (AlgebraicClosure Lᵤ))).codRestrict
    (separableClosure Kᵥ (AlgebraicClosure Kᵥ)).toSubalgebra fun _ ↦
      mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable Kᵥ _)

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
  set ψ := algebraicClosureAlgEquiv K L e
  -- `τ' = ψ ∘ τ ∘ ψ⁻¹ ∈ G_{K_v}` represents the symbol of the norm
  let τ' : Field.absoluteGaloisGroup Kᵥ := ψ.autCongr (τ.restrictScalars Kᵥ)
  have hN := ClassFieldTheory.geometricArtinMap_norm_of_semiconj Lᵤ
    -- `adicCompletionEmbedding` is defined as `ψ ∘ algebraMap` corestricted to the separable
    -- closure, so its coercion back to `AlgebraicClosure Kᵥ` is `ψ ∘ algebraMap` by definition
    (adicCompletionEmbedding K L e) ψ.toRingEquiv (fun _ ↦ rfl) y τ τ'
    (fun x ↦ by
      rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.autCongr_apply,
        AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      exact congrArg ψ (AlgEquiv.restrictScalars_apply Kᵥ τ x).symm) hτ
  -- the images of `τ'` and `τ` in `D_A` act on `Ω` in the same way
  have hj : absoluteGaloisGroupEquivDecompositionSubgroup K e τ' =
      res (absoluteGaloisGroupEquivDecompositionSubgroup L e τ) := by
    refine Subtype.ext (AlgEquiv.ext fun x ↦ e.injective ?_)
    have hx : ((res (absoluteGaloisGroupEquivDecompositionSubgroup L e τ) :
        Ω ≃ₐ[K] Ω)) x = (absoluteGaloisGroupEquivDecompositionSubgroup L e τ : Ω ≃ₐ[L] Ω) x := by
      simp only [res, ValuationSubring.coe_decompositionSubgroupRestrictScalars,
        AlgEquiv.restrictScalars_apply]
    rw [apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply, hx]
    refine Eq.trans ?_ (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply L e τ x).symm
    have h : ψ.symm ((algebraicClosureEquiv K e).symm (e x)) =
        (algebraicClosureEquiv L e).symm (e x) := by
      simp only [ψ, algebraicClosureAlgEquiv_symm_apply, AlgEquiv.apply_symm_apply]
    exact (congrArg (fun w ↦ algebraicClosureEquiv K e (ψ (τ.toRingEquiv w))) h).trans
      ((algebraicClosureEquiv K e).apply_symm_apply _)
  rw [geometricArtinMapAt_eq_mk K e hN, hj, ← TopologicalAbelianization.map_mk res hres,
    ← geometricArtinMapAt_eq_mk L e hτ, hy, TopologicalAbelianization.map_mk]

end TauCeti.PadicAlgCl
