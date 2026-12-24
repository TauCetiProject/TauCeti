/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.RingTheory.Norm.Equiv

/-!
# Norms and the local Artin map at a place

Let `K ⊆ L` be number fields inside a field `Ω`, and `e : Ω →+* ℚ_pᵃˡᵍ` an embedding. Then `e`
induces a prime `u` of `L` above the prime `v` of `K` induced by `e`
(`RingHom.liesOver_padicPrime_comp_algebraMap`), so the completion `L_u` is a finite extension of
`K_v`. When `Ω` is algebraically closed and normal over `K` and over `L`, the place
`A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω` carries the local Artin maps
`Art^K_A = TauCeti.PadicAlgCl.geometricArtinMapAt K e` and `Art^L_A = geometricArtinMapAt L e`.
This file proves that they are compatible with the norm of `L_u/K_v`.

The map `Art^K_A` also detects norms from `L_u` through characters cut out by `L`. If the kernel
of a homomorphism `χ` from `D_A^ab`, read on `D_A`, is `D_A ∩ G_L`, then the image of `L_u` in the
algebraic closure of `K_v` has a normal fixing subgroup, so `L_u/K_v` is Galois
(`InfiniteGalois.normal_iff_isGalois`). If moreover `χ(Art^K_A(x)) = 1`, a representative of the
Artin symbol of `x` fixes `L_u`, so `x` is a norm from `L_u`
(`TauCeti.ClassFieldTheory.mem_normGroup_of_mk_eq_artinMap_of_fixes`).

## Main results

* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits_eq_mk`: if `τ ∈ G_{L_u}` represents the
  geometric local Artin symbol of `y`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of the image of
  `τ` in `D_A ∩ G_L`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt_normUnits`: if `Art^L_A(y)` is the class of
  `g ∈ D_A ∩ G_L`, then `Art^K_A(N_{L_u/K_v}(y))` is the class of `g`.
* `TauCeti.PadicAlgCl.mem_normGroup_of_map_geometricArtinMapAt_eq_one`: if a homomorphism `χ`
  from `D_A^ab` kills the class of `g ∈ D_A` exactly when `g ∈ D_A ∩ G_L`, and
  `χ(Art^K_A(x)) = 1`, then `x` is a norm from `L_u`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/ClassField/Local/ArtinMap.lean`
  (declaration `New.IsPlaceOver.localArtin_localNorm`; the kernel criterion corresponds to the
  field `exists_localNorm_eq` of the structure `New.IsNormCompatible`, which
  `New.IsPlaceOver.isNormCompatible` establishes); Apache 2.0, Copyright 2026 Anthropic, PBC.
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

/-- The `K_v`-isomorphism `ι_K⁻¹ ∘ ι_L` between the algebraic closures of `L_u` and of `K_v`,
where `ι_K = algebraicClosureEquiv K e` and `ι_L = algebraicClosureEquiv L e`. -/
private def algebraicClosureAlgEquiv : AlgebraicClosure Lᵤ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ :=
  AlgEquiv.ofCommutes
    ((algebraicClosureEquiv L e).toRingEquiv.trans (algebraicClosureEquiv K e).symm.toRingEquiv)
    fun c ↦ (algebraicClosureEquiv K e).injective <| by
      simp [IsScalarTower.algebraMap_apply Kᵥ Lᵤ (AlgebraicClosure Lᵤ)]

/-- `algebraicClosureAlgEquiv K L e` is `ι_K⁻¹ ∘ ι_L`. -/
private theorem algebraicClosureAlgEquiv_apply (z : AlgebraicClosure Lᵤ) :
    algebraicClosureAlgEquiv K L e z =
      (algebraicClosureEquiv K e).symm (algebraicClosureEquiv L e z) := by
  rw [algebraicClosureAlgEquiv, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv]

/-- The `K_v`-embedding of `L_u` in the algebraic closure of `K_v` given by
`algebraicClosureAlgEquiv`. -/
private def adicCompletionAlgHom : Lᵤ →ₐ[Kᵥ] AlgebraicClosure Kᵥ :=
  (algebraicClosureAlgEquiv K L e).toAlgHom.comp
    (IsScalarTower.toAlgHom Kᵥ Lᵤ (AlgebraicClosure Lᵤ))

/-- `adicCompletionAlgHom K L e` is `algebraicClosureAlgEquiv K L e ∘ algebraMap`. -/
private theorem adicCompletionAlgHom_apply (c : Lᵤ) :
    adicCompletionAlgHom K L e c = algebraicClosureAlgEquiv K L e (algebraMap Lᵤ _ c) := by
  rw [adicCompletionAlgHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    AlgEquiv.toAlgHom_apply]

variable [IsAlgClosed Ω] [Normal K Ω] [Normal L Ω]

/-- The conjugate of `τ ∈ G_{L_u}` by `algebraicClosureAlgEquiv` acts on `Ω` through `D_A` as the
image of `τ` in `D_A ∩ G_L` does. -/
private theorem absoluteGaloisGroupEquivDecompositionSubgroup_autCongr
    (τ : Gal(AlgebraicClosure Lᵤ/Lᵤ)) :
    (absoluteGaloisGroupEquivDecompositionSubgroup K e
        ((algebraicClosureAlgEquiv K L e).autCongr (τ.restrictScalars Kᵥ)) : Ω ≃ₐ[K] Ω) =
      (absoluteGaloisGroupEquivDecompositionSubgroup L e τ : Ω ≃ₐ[L] Ω).restrictScalars K := by
  set ψ := algebraicClosureAlgEquiv K L e
  have hψ (x : Ω) : ψ (toAlgebraicClosureAdicCompletion L e x) =
      toAlgebraicClosureAdicCompletion K e x := by
    rw [algebraicClosureAlgEquiv_apply, toAlgebraicClosureAdicCompletion_apply,
      toAlgebraicClosureAdicCompletion_apply, AlgEquiv.apply_symm_apply]
  have h (x : Ω) : toAlgebraicClosureAdicCompletion K e
      ((absoluteGaloisGroupEquivDecompositionSubgroup K e
        (ψ.autCongr (τ.restrictScalars Kᵥ)) : Ω ≃ₐ[K] Ω) x) =
      toAlgebraicClosureAdicCompletion K e
        ((absoluteGaloisGroupEquivDecompositionSubgroup L e τ : Ω ≃ₐ[L] Ω) x) := by
    rw [toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply,
      ← hψ, ← hψ,
      toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply,
      AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply, ψ.symm_apply_apply,
      AlgEquiv.restrictScalars_apply]
  exact AlgEquiv.ext fun x ↦ (toAlgebraicClosureAdicCompletion K e).injective (h x)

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
  -- Both algebraic closures are identified with `ℚ_pᵃˡᵍ`; the composite `ψ` extends an embedding
  -- `iota` of `L_u` in `K_vˢ`, and conjugating `τ` by `ψ` gives `τ' ∈ G_{K_v}`.
  set ψ := algebraicClosureAlgEquiv K L e
  let iota : Lᵤ →ₐ[Kᵥ] SeparableClosure Kᵥ :=
    (adicCompletionAlgHom K L e).codRestrict
      (separableClosure Kᵥ (AlgebraicClosure Kᵥ)).toSubalgebra fun _ ↦
        mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable Kᵥ _)
  have hiota (c : Lᵤ) : ψ.toRingEquiv (algebraMap Lᵤ (AlgebraicClosure Lᵤ) c) = iota c := by
    rw [AlgHom.coe_codRestrict, adicCompletionAlgHom_apply, AlgEquiv.coe_toRingEquiv]
  set τ' : Field.absoluteGaloisGroup Kᵥ := ψ.autCongr (τ.restrictScalars Kᵥ)
  -- `τ' (ψ z)` unfolds to `ψ (τ (ψ⁻¹ (ψ z)))`.
  have hττ' (z : AlgebraicClosure Lᵤ) : ψ.toRingEquiv (τ.toRingEquiv z) =
      τ'.toRingEquiv (ψ.toRingEquiv z) :=
    congrArg (fun w ↦ ψ (τ.toRingEquiv w)) (ψ.symm_apply_apply z).symm
  -- The image of `τ` in `G_{K_v}` along `iota` is `τ'` up to conjugation, which is invisible in
  -- `G_{K_v}^ab`; so `τ'` represents the geometric Artin symbol of the norm of `y`.
  obtain ⟨γ, -, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj Kᵥ Lᵤ iota ψ.toRingEquiv hiota
  have hτ' : (τ' : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ (Algebra.normUnits Kᵥ y) := by
    rw [← ClassFieldTheory.geometricArtinMap_norm Lᵤ iota y τ hτ, hγ τ τ' hττ',
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]
  -- In `D_A`, the image of `τ'` is the image of `τ` in `D_A ∩ G_L`, that is `g'`.
  rw [geometricArtinMapAt_eq_mk K e hτ']
  exact congrArg _ (Subtype.ext
    ((absoluteGaloisGroupEquivDecompositionSubgroup_autCongr K L e τ).trans hg'.symm))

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

/-! ### Norms from the kernel of a character -/

/-- An element of `G_{K_v}` fixes the image of `L_u` exactly when its image in `D_A` comes from
`D_A ∩ G_L`. -/
private theorem mem_fixingSubgroup_fieldRange_adicCompletionAlgHom_iff
    (σ : Gal(AlgebraicClosure Kᵥ/Kᵥ)) :
    σ ∈ (adicCompletionAlgHom K L e).fieldRange.fixingSubgroup ↔
      ∃ h : ((integerValuationSubring p).comap e).decompositionSubgroup L,
        (h : Ω ≃ₐ[L] Ω).restrictScalars K =
          absoluteGaloisGroupEquivDecompositionSubgroup K e σ := by
  set ψ := algebraicClosureAlgEquiv K L e
  set j := absoluteGaloisGroupEquivDecompositionSubgroup L e
  refine ⟨fun hσ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · -- `σ` is the conjugate of the automorphism `ψ⁻¹ ∘ σ ∘ ψ` of the algebraic closure of `L_u`
    have hc (c : Lᵤ) : σ (ψ (algebraMap Lᵤ _ c)) = ψ (algebraMap Lᵤ _ c) := by
      rw [← adicCompletionAlgHom_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
        (AlgHom.mem_fieldRange.mpr ⟨c, rfl⟩)
    let τ : Gal(AlgebraicClosure Lᵤ/Lᵤ) := AlgEquiv.ofCommutes
      (ψ.toRingEquiv.trans (σ.toRingEquiv.trans ψ.symm.toRingEquiv)) fun c ↦ by
        rw [RingEquiv.trans_apply, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
          AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, ψ.symm_apply_eq]
        exact hc c
    have hτ : ψ.autCongr (τ.restrictScalars Kᵥ) = σ := AlgEquiv.ext fun z ↦ by
      simp only [τ, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
        AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        AlgEquiv.apply_symm_apply]
    exact ⟨j τ, (absoluteGaloisGroupEquivDecompositionSubgroup_autCongr K L e τ).symm.trans
      (by rw [hτ])⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ : Gal(AlgebraicClosure Lᵤ/Lᵤ), j τ = h := j.surjective h
    have hτ : ψ.autCongr (τ.restrictScalars Kᵥ) = σ :=
      (absoluteGaloisGroupEquivDecompositionSubgroup K e).injective <| Subtype.ext <|
        (absoluteGaloisGroupEquivDecompositionSubgroup_autCongr K L e τ).trans hh
    rw [← hτ, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      adicCompletionAlgHom_apply, ψ.symm_apply_apply, AlgEquiv.restrictScalars_apply,
      AlgEquiv.commutes]

/-- **Norms from the kernel of a character at a place of `Ω`.** Let `K ⊆ L` be number fields
inside an algebraically closed field `Ω` that is normal over `K` and over `L`, and let `u` and `v`
be the primes of `L` and `K` below the place `A` of `Ω` induced by `e`. Let `χ` be a homomorphism
from `D_A^ab` that kills the class of `g ∈ D_A` exactly when `g` lies in `D_A ∩ G_L`. If
`χ(Art^K_A(x)) = 1` for `x ∈ K_vˣ`, then `x` is a norm from `L_u`. The hypothesis on `χ` forces
`L_u/K_v` to be abelian: the preimage of the kernel of `χ` in `G_{K_v}` fixes `L_u` and is normal,
with abelian quotient. See also `TauCeti.ClassFieldTheory.localArtinAt_eq_one_iff_mem_normGroup`
for a finite abelian extension of number fields. -/
theorem mem_normGroup_of_map_geometricArtinMapAt_eq_one {M : Type*} [Group M]
    (χ : TopologicalAbelianization (((integerValuationSubring p).comap e).decompositionSubgroup K)
      →* M)
    (hχ : ∀ g : ((integerValuationSubring p).comap e).decompositionSubgroup K,
      χ (g : TopologicalAbelianization _) = 1 ↔
        ∃ h : ((integerValuationSubring p).comap e).decompositionSubgroup L,
          (h : Ω ≃ₐ[L] Ω).restrictScalars K = g)
    {x : (Kᵥ)ˣ} (hx : χ (geometricArtinMapAt K e x) = 1) :
    x ∈ normGroup Kᵥ Lᵤ := by
  set F := (adicCompletionAlgHom K L e).fieldRange
  set j := absoluteGaloisGroupEquivDecompositionSubgroup K e
  have hF (σ : Field.absoluteGaloisGroup Kᵥ) :
      σ ∈ F.fixingSubgroup ↔ χ (j σ : TopologicalAbelianization _) = 1 :=
    (mem_fixingSubgroup_fieldRange_adicCompletionAlgHom_iff K L e σ).trans (hχ (j σ)).symm
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.geometricArtinMap Kᵥ x)
  have hτF : τ ∈ F.fixingSubgroup := (hF τ).mpr (by rwa [geometricArtinMapAt_eq_mk K e hτ] at hx)
  -- `G_F` is the preimage of the kernel of `χ`, hence normal, so `F/K_v` is Galois.
  have hnormal : F.fixingSubgroup.Normal := by
    have hker : F.fixingSubgroup = (χ.comp ((QuotientGroup.mk' _).comp
        (j : Field.absoluteGaloisGroup Kᵥ →* _))).ker :=
      Subgroup.ext fun σ ↦ (hF σ).trans MonoidHom.mem_ker.symm
    rw [hker]
    exact MonoidHom.normal_ker _
  have hgal : IsGalois Kᵥ F := (InfiniteGalois.normal_iff_isGalois F).mp hnormal
  let ι := (adicCompletionAlgHom K L e).equivFieldRange
  have hfin : FiniteDimensional Kᵥ F := Module.Finite.equiv ι.toLinearEquiv
  rw [ι.normGroup_eq]
  refine ClassFieldTheory.mem_normGroup_of_mk_eq_artinMap_of_fixes Kᵥ τ⁻¹ ?_ F
    fun z ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp (inv_mem hτF) z z.prop
  rw [QuotientGroup.mk_inv, hτ, ClassFieldTheory.geometricArtinMap_apply, inv_inv]

end TauCeti.PadicAlgCl
