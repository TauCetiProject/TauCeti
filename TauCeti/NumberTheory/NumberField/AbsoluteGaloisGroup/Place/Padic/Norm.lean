/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups

/-!
# Norm functoriality of the local Artin map at a place

Let `K ⊆ L` be number fields inside a field `Ω`, and `e : Ω →+* ℚ_pᵃˡᵍ` an embedding. Then `e`
induces a prime `u` of `L` above the prime `v` of `K` induced by `e`
(`RingHom.liesOver_padicPrime_comp_algebraMap`), so the completion `L_u` is a finite extension of
`K_v`. When `Ω` is algebraically closed and normal over `K` and over `L`, the place
`A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω` carries the local Artin maps
`Art^K_A = TauCeti.PadicAlgCl.geometricArtinMapAt K e` and `Art^L_A = geometricArtinMapAt L e`.
This file proves that they are compatible with the norm of `L_u/K_v`.

## Main results

* `RingHom.liesOver_padicPrime_comp_algebraMap`: for `σ : Ω →+* F` and `K ⊆ L ⊆ Ω`, the prime of `L`
  induced by `σ` lies over the prime of `K` induced by `σ`.
* `RingHom.adicCompletionAlgHom_adicCompletionExtension`: the extension of `σ` to `L_u`, restricted
  to `K_v` along `K_v → L_u`, is the extension of `σ` to `K_v`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits_eq_mk`: if `τ ∈ G_{L_u}` represents the
  geometric local Artin symbol of `y`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of the image of
  `τ` in `D_A ∩ G_L`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits`: if `Art^L_A(y)` is the class of
  `g ∈ D_A ∩ G_L`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of `g`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/ClassField/Local/ArtinMap.lean`
  (declaration `New.IsPlaceOver.localArtin_localNorm`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  The ShortGRH roadmap cites that declaration for this result. The proof here does not follow it:
  it transports the norm functoriality of the geometric local Artin map along
  `TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl
open scoped AdicCompletionExtension

namespace RingHom

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] {Ω F : Type*} [Semiring Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [NormedDivisionRing F] [NormedAlgebra ℚ_[p] F] (σ : Ω →+* F)

/-- For number fields `K ⊆ L` in `Ω` and `σ : Ω →+* F`, the prime of `L` induced by `σ` lies over
the prime of `K` induced by `σ`. -/
instance liesOver_padicPrime_comp_algebraMap :
    ((σ.comp (algebraMap L Ω)).padicPrime p).asIdeal.LiesOver
      ((σ.comp (algebraMap K Ω)).padicPrime p).asIdeal := by
  refine ⟨?_⟩
  rw [IsScalarTower.algebraMap_eq K L Ω, ← RingHom.comp_assoc, asIdeal_padicPrime_comp,
    Ideal.under_def, NumberField.inst_ringOfIntegersAlgebra, RingHom.algebraMap_toAlgebra]

/-- The extension of `σ` to the completion `L_u`, restricted to `K_v` along the extension of
completions `K_v → L_u`, is the extension of `σ` to `K_v`. -/
theorem adicCompletionAlgHom_adicCompletionExtension
    (x : ((σ.comp (algebraMap K Ω)).padicPrime p).adicCompletion K) :
    (σ.comp (algebraMap L Ω)).adicCompletionAlgHom p
        (HeightOneSpectrum.adicCompletionExtension K L _ _ x) =
      (σ.comp (algebraMap K Ω)).adicCompletionAlgHom p x := by
  have h := (σ.comp (algebraMap K Ω)).eq_adicCompletionExtension_of_continuous p
    (f := ((σ.comp (algebraMap L Ω)).adicCompletionAlgHom p :
      ((σ.comp (algebraMap L Ω)).padicPrime p).adicCompletion L →+* F).comp
        (HeightOneSpectrum.adicCompletionExtension K L _ _))
    (((σ.comp (algebraMap L Ω)).continuous_adicCompletionAlgHom p).comp
      (HeightOneSpectrum.continuous_adicCompletionExtension K L _ _))
    fun x ↦ by
      rw [RingHom.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]
      exact ((σ.comp (algebraMap L Ω)).adicCompletionAlgHom_algebraMap p _).trans
        (congrArg σ (IsScalarTower.algebraMap_apply K L Ω x).symm)
  exact (DFunLike.congr_fun h x).trans (by rw [RingHom.coe_adicCompletionAlgHom])

end RingHom

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
  [NumberField L] [Algebra K L] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [IsScalarTower K L Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

local notation "Lᵤ" =>
  HeightOneSpectrum.adicCompletion L (RingHom.padicPrime (RingHom.comp e (algebraMap L Ω)) p)

variable [IsAlgClosed Ω] [Normal K Ω] [Normal L Ω]

/-- **Norm functoriality at a place, on representatives.** Let `K ⊆ L ⊆ Ω` be number fields,
and let `u` and `v` be the primes of `L` and `K` below the place `A` of `Ω` induced by `e`. If
`τ ∈ G_{L_u}` represents the geometric local Artin symbol of `y ∈ L_uˣ`, then
`Art^K_A(N_{L_u/K_v}(y))` is the class of the image of `τ` in `D_A ∩ G_L`, read in the decomposition
group of `A` over `K` as `g'`.

It is the norm functoriality `TauCeti.ClassFieldTheory.geometricArtinMap_norm` of the geometric
local Artin maps, transported along
`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup` for `K` and for `L`. -/
theorem geometricArtinMapAt_normUnits_eq_mk {y : (Lᵤ)ˣ} {τ : Field.absoluteGaloisGroup Lᵤ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Lᵤ) =
      ClassFieldTheory.geometricArtinMap Lᵤ y)
    {g' : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg' : (g' : Ω ≃ₐ[K] Ω) =
      (absoluteGaloisGroupEquivDecompositionSubgroup L e τ : Ω ≃ₐ[L] Ω).restrictScalars K) :
    geometricArtinMapAt K e (Algebra.normUnits Kᵥ y) = (g' : TopologicalAbelianization _) := by
  -- Both algebraic closures are identified with `ℚ_pᵃˡᵍ`; the composite `φ` extends an embedding
  -- `iota` of `L_u` in `K_vˢ`, and conjugating `τ` by `φ` gives `τ' ∈ G_{K_v}`.
  let φ : AlgebraicClosure Lᵤ ≃+* AlgebraicClosure Kᵥ :=
    (algebraicClosureEquiv L e).toRingEquiv.trans (algebraicClosureEquiv K e).symm.toRingEquiv
  have hφ (c : Kᵥ) : φ (algebraMap Lᵤ _ (algebraMap Kᵥ Lᵤ c)) =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) c := by
    apply (algebraicClosureEquiv K e).injective
    simp [φ, RingHom.adicCompletionAlgHom_adicCompletionExtension]
  let iota : Lᵤ →ₐ[Kᵥ] SeparableClosure Kᵥ :=
    { toRingHom := (φ.toRingHom.comp (algebraMap Lᵤ _)).codRestrict
        (separableClosure Kᵥ (AlgebraicClosure Kᵥ)) fun _ ↦
          mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable Kᵥ _)
      commutes' := fun c ↦ Subtype.ext (hφ c) }
  let τ' : Field.absoluteGaloisGroup Kᵥ :=
    AlgEquiv.ofCommutes (φ.symm.trans (τ.toRingEquiv.trans φ)) fun c ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← hφ c, φ.symm_apply_apply]
      exact congrArg φ (τ.commutes _)
  have hττ' (z : AlgebraicClosure Lᵤ) : φ (τ.toRingEquiv z) = τ'.toRingEquiv (φ z) :=
    congrArg (fun w ↦ φ (τ.toRingEquiv w)) (φ.symm_apply_apply z).symm
  -- The image of `τ` in `G_{K_v}` along `iota` is `τ'` up to conjugation, which is invisible in
  -- `G_{K_v}^ab`; so `τ'` represents the geometric Artin symbol of the norm of `y`.
  obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj Kᵥ Lᵤ iota φ fun _ ↦ rfl
  have hτ' : (τ' : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ (Algebra.normUnits Kᵥ y) := by
    rw [← ClassFieldTheory.geometricArtinMap_norm Lᵤ iota y τ hτ, hγ τ τ' hττ',
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]
  -- In `D_A`, the image of `τ'` is `g'`, as both act on `e(Ω)` through `τ`.
  rw [geometricArtinMapAt_eq_mk K e hτ']
  refine congrArg _ (Subtype.ext (AlgEquiv.ext fun x ↦ e.injective <|
    (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ' x).trans <|
      Eq.trans ?_ ((apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply L e τ x).symm.trans
        (congrArg (fun σ : Ω ≃ₐ[K] Ω ↦ e (σ x)) hg').symm)))
  -- `ι_K⁻¹ (e x) = φ w` for `w = ι_L⁻¹ (e x)`, and `τ'` acts on `φ w` as `φ (τ w)`
  set w := (algebraicClosureEquiv L e).symm (e x)
  have hw : (algebraicClosureEquiv K e).symm (e x) = φ w := by simp [φ, w]
  rw [hw]
  exact (congrArg (algebraicClosureEquiv K e) (hττ' w).symm).trans
    ((algebraicClosureEquiv K e).apply_symm_apply _)

/-- **Norm functoriality of the local Artin map at a place of `Ω`.** Let `K ⊆ L ⊆ Ω` be number
fields, and let `u` and `v` be the primes of `L` and `K` below the place `A` of `Ω` induced by `e`.
If `Art^L_A(y)` is the class of `g ∈ D_A ∩ G_L` for `y ∈ L_uˣ`, then `Art^K_A(N_{L_u/K_v}(y))` is
the class of `g`, read in the decomposition group of `A` over `K` as `g'`:

```text
Art^K_A (N_{L_u/K_v} y) = [g].
```
-/
theorem geometricArtinMapAt_normUnits (y : (Lᵤ)ˣ)
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup L}
    (hg : geometricArtinMapAt L e y = (g : TopologicalAbelianization _))
    {g' : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hgg' : (g' : Ω ≃ₐ[K] Ω) = (g : Ω ≃ₐ[L] Ω).restrictScalars K) :
    geometricArtinMapAt K e (Algebra.normUnits Kᵥ y) = (g' : TopologicalAbelianization _) := by
  let A := (integerValuationSubring p).comap e
  -- Restricting scalars from `L` to `K` maps `D_A ∩ G_L` continuously into `D_A`.
  let r : A.decompositionSubgroup L →* A.decompositionSubgroup K :=
    ((AlgEquiv.restrictScalarsHom K).comp (A.decompositionSubgroup L).subtype).codRestrict _
      fun h ↦ (ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A _).mpr h.property
  have hr : Continuous r :=
    ((AlgEquiv.continuous_restrictScalarsHom K L Ω).comp continuous_subtypeVal).subtype_mk _
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.geometricArtinMap Lᵤ y)
  -- `[g]` and the class of the image of `τ` agree in `(D_A ∩ G_L)^ab`, so their images in `D_A^ab`
  -- agree too.
  rw [geometricArtinMapAt_normUnits_eq_mk K L e hτ (g' := r _)
      (AlgEquiv.restrictScalarsHom_apply K _), ← TopologicalAbelianization.map_mk r hr,
    ← geometricArtinMapAt_eq_mk L e hτ, hg, TopologicalAbelianization.map_mk]
  exact congrArg _ (Subtype.ext ((AlgEquiv.restrictScalarsHom_apply K (g : Ω ≃ₐ[L] Ω)).trans
    hgg'.symm))

end TauCeti.PadicAlgCl
