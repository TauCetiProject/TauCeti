/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
import TauCeti.Algebra.Algebra.Equiv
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

* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits_eq_mk`: if `τ ∈ G_{L_u}` represents the
  geometric local Artin symbol of `y`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of the image of
  `τ` in `D_A ∩ G_L`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits`: if `Art^L_A(y)` is the class of
  `g ∈ D_A ∩ G_L`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of `g`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/ClassField/Local/ArtinMap.lean`
  (declaration `New.IsPlaceOver.localArtin_localNorm`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl
open scoped AdicCompletionExtension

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

/-- **Norm functoriality at a place, on representatives.** Let `K ⊆ L` be number fields inside an
algebraically closed field `Ω` that is normal over `K` and over `L`, and let `u` and `v` be the
primes of `L` and `K` below the place `A` of `Ω` induced by `e`. If `τ ∈ G_{L_u}` represents the
geometric local Artin symbol of `y ∈ L_uˣ`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of the image
of `τ` in `D_A ∩ G_L`, read in the decomposition group of `A` over `K` as `g'`. -/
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
  have hφ (c : Kᵥ) : φ (algebraMap Kᵥ (AlgebraicClosure Lᵤ) c) =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) (RingEquiv.refl Kᵥ c) := by
    apply (algebraicClosureEquiv K e).injective
    simp [φ, IsScalarTower.algebraMap_apply Kᵥ Lᵤ (AlgebraicClosure Lᵤ)]
  let iota : Lᵤ →ₐ[Kᵥ] SeparableClosure Kᵥ :=
    { toRingHom := (φ.toRingHom.comp (algebraMap Lᵤ _)).codRestrict
        (separableClosure Kᵥ (AlgebraicClosure Kᵥ)) fun _ ↦
          mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable Kᵥ _)
      commutes' := fun c ↦ Subtype.ext <| (congrArg φ
        (IsScalarTower.algebraMap_apply Kᵥ Lᵤ (AlgebraicClosure Lᵤ) c).symm).trans (hφ c) }
  obtain ⟨τ', hττ'⟩ : ∃ τ' : Field.absoluteGaloisGroup Kᵥ,
      ∀ z : AlgebraicClosure Lᵤ, φ (τ.toRingEquiv z) = τ'.toRingEquiv (φ z) :=
    ⟨RingEquiv.algAutCongr (RingEquiv.refl Kᵥ) φ hφ (τ.restrictScalars Kᵥ),
      RingEquiv.semiconj_algAutCongr (RingEquiv.refl Kᵥ) φ hφ (τ.restrictScalars Kᵥ)⟩
  -- The image of `τ` in `G_{K_v}` along `iota` is `τ'` up to conjugation, which is invisible in
  -- `G_{K_v}^ab`; so `τ'` represents the geometric Artin symbol of the norm of `y`.
  obtain ⟨γ, -, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj Kᵥ Lᵤ iota φ fun _ ↦ rfl
  have hτ' : (τ' : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ (Algebra.normUnits Kᵥ y) := by
    rw [← ClassFieldTheory.geometricArtinMap_norm Lᵤ iota y τ hτ, hγ τ τ' hττ',
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]
  -- In `D_A`, the image of `τ'` is `g'`: embed `Ω` in both algebraic closures by `ι⁻¹ ∘ e`, which
  -- is compatible with `φ`, and compare the actions of `τ` and `τ'`.
  have hφe (x : Ω) : φ (toAlgebraicClosureAdicCompletion L e x) =
      toAlgebraicClosureAdicCompletion K e x := by simp [φ]
  have hg'' (x : Ω) : toAlgebraicClosureAdicCompletion K e
      ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ' : Ω ≃ₐ[K] Ω) x) =
        toAlgebraicClosureAdicCompletion K e ((g' : Ω ≃ₐ[K] Ω) x) := by
    refine (toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply
      K e τ' x).trans ?_
    rw [hg', AlgEquiv.restrictScalars_apply, ← hφe, ← hφe]
    exact (hττ' _).symm.trans (congrArg φ
      (toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply
        L e τ x).symm)
  rw [geometricArtinMapAt_eq_mk K e hτ']
  exact congrArg _ (Subtype.ext (AlgEquiv.ext fun x ↦
    (toAlgebraicClosureAdicCompletion K e).injective (hg'' x)))

/-- **Norm functoriality of the local Artin map at a place of `Ω`.** Let `K ⊆ L` be number fields
inside an algebraically closed field `Ω` that is normal over `K` and over `L`, and let `u` and `v`
be the primes of `L` and `K` below the place `A` of `Ω` induced by `e`. If `Art^L_A(y)` is the
class of `g ∈ D_A ∩ G_L` for `y ∈ L_uˣ`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of `g`, read in
the decomposition group of `A` over `K` as `g'`:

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
