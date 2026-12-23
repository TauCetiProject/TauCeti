/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal

/-!
# Dynamic subgroups of cocharacters through a diagonalizable subgroup

Let `π : H →ₐc[R] R[X]` present a group morphism `D(X) → G = Spec H` from the diagonalizable
group of a commutative group `X`, for instance a chosen split maximal torus `T`. A cocharacter
`ψ : X →* Multiplicative ℤ` of `D(X)` gives the cocharacter `λ = π.cocharacter ψ` of `G`.

The `λ`-weights of the adjoint representation are read off from the `D(X)`-weights through the
pairing: the `λ`-weight space of weight `n` is the sum of the `D(X)`-weight spaces `𝔤_χ` with
`⟨χ, ψ⟩ = n`. Consequently, with finite projective cotangent module,

* `Lie P_G(λ)` is the sum of the `𝔤_χ` with `⟨χ, ψ⟩ ≥ 0`;
* `Lie U_G(λ)` is the sum of the `𝔤_χ` with `⟨χ, ψ⟩ > 0`;
* `Lie Z_G(λ)` is the sum of the `𝔤_χ` with `⟨χ, ψ⟩ = 0`.

When `π` is surjective, so that `D(X)` is a closed subgroup of `G`, it is contained in the
dynamic Levi `Z_G(λ)`. None of these statements needs a field, smoothness, reductivity or
maximality of the diagonalizable subgroup.

## Main declarations

* `BialgHom.adjointWeightSpace_cocharacter` and `BialgHom.iSup_adjointWeightSpace_cocharacter`:
  the `λ`-weight spaces and their sums in terms of the `D(X)`-weight spaces.
* `BialgHom.adjointWeightSpace_cocharacter_eq_bot_iff`: a nonzero integer `n` is not a `λ`-weight
  exactly when no nontrivial adjoint weight `χ` of `D(X)` has `⟨χ, ψ⟩ = n`.
* `BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule`,
  `BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule` and
  `BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule`: the Lie algebras of
  `P_G(λ)`, `U_G(λ)` and `Z_G(λ)` in `D(X)`-weight spaces.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_le_kerOfSurjective`: a closed diagonalizable
  subgroup lies in `Z_G(λ)`.
* `BialgHom.mapDomain_mem_levi_cocharacter`: the points of `D(X)` map into `Z_G(λ)`, whether or
  not `π` is surjective.
* `TauCeti.SplitMaximalTorus.leviDefiningHopfIdeal_cocharacter_le_definingIdeal`: the case of a
  chosen split maximal torus `T`, with `π = T.coordinateMap.hom`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

namespace BialgHom

open TauCeti

universe u v w

section Levi

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)

/-- A closed diagonalizable subgroup lies in the dynamic Levi subgroup of each of its
cocharacters. -/
theorem leviDefiningHopfIdeal_cocharacter_le_kerOfSurjective (hπ : Function.Surjective π)
    (ψ : X →* Multiplicative ℤ) :
    Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ) ≤ HopfIdeal.kerOfSurjective π hπ := by
  rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    toMultiplicativeBialgEquiv_comp_cocharacter]
  exact BialgHom.centralizerHopfIdeal_comp_le_kerOfSurjective _ hπ _

/-- The image in `G` of every point of the diagonalizable group `D(X)` lies in the dynamic Levi
subgroup of each cocharacter through `D(X)`. No surjectivity of `π` is needed. -/
theorem mapDomain_mem_levi_cocharacter {A : Type*} [CommRing A] [Algebra R A]
    (ψ : X →* Multiplicative ℤ) (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    BialgHom.mapDomain π t ∈ Cocharacter.levi A (π.cocharacter ψ) := by
  rw [← cocharacter_id_comp]
  refine Cocharacter.mapDomain_mem_levi π _ ?_
  rw [Cocharacter.levi_eq_top]
  exact Subgroup.mem_top t

/-- The points of `D(X)` normalize the dynamic unipotent subgroup `U_G(λ)`, so the subgroup which
the two generate consists of the products of a point of `D(X)` and a point of `U_G(λ)`. -/
theorem mem_range_mapDomain_sup_unipotent_cocharacter_iff {A : Type*} [CommRing A] [Algebra R A]
    {ψ : X →* Multiplicative ℤ} {g : WithConv (H →ₐ[R] A)} :
    g ∈ (BialgHom.mapDomain (A := A) π).range ⊔ Cocharacter.unipotent A (π.cocharacter ψ) ↔
      ∃ t, ∃ u ∈ Cocharacter.unipotent A (π.cocharacter ψ), BialgHom.mapDomain π t * u = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right] at hg
    · obtain ⟨_, ⟨t, rfl⟩, u, hu, rfl⟩ := hg
      exact ⟨t, u, hu, rfl⟩
    · rintro _ ⟨t, rfl⟩
      have ht := Cocharacter.levi_le_parabolic (π.mapDomain_mem_levi_cocharacter ψ t)
      refine Subgroup.mem_normalizer_iff.mpr fun u ↦
        ⟨Cocharacter.conj_mem_unipotent ht, fun hu ↦ ?_⟩
      simpa [mul_assoc] using Cocharacter.conj_mem_unipotent (inv_mem ht) hu
  · rintro ⟨t, u, hu, rfl⟩
    exact Subgroup.mul_mem_sup ⟨t, rfl⟩ hu

end Levi

/-! ### Lie algebras -/

section Tangent

variable {R H : Type u} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The weight-`n` space of the adjoint action of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ = n`. -/
theorem adjointWeightSpace_cocharacter (ψ : X →* Multiplicative ℤ) (n : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ))
        (Multiplicative.ofAdd n) =
      ⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = n), Derivation.adjointWeightSpace π χ := by
  rw [toMultiplicativeBialgEquiv_comp_cocharacter,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
  refine iSup_congr fun χ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [Set.mem_preimage, Set.mem_singleton_iff, DiagonalizableGroup.pairing_def]
  exact ⟨fun h ↦ by rw [h, toAdd_ofAdd], fun h ↦ by rw [← h, ofAdd_toAdd]⟩

/-- For `n ≠ 0`, the cocharacter of `ψ` has no adjoint weight `n` exactly when no nontrivial
adjoint weight `χ` of `D(X)` has `⟨χ, ψ⟩ = n`. -/
theorem adjointWeightSpace_cocharacter_eq_bot_iff (ψ : X →* Multiplicative ℤ) {n : ℤ}
    (hn : n ≠ 0) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ))
        (Multiplicative.ofAdd n) = ⊥ ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ n := by
  rw [adjointWeightSpace_cocharacter, iSup₂_eq_bot]
  refine ⟨fun h χ hχ hpair ↦ (Derivation.mem_nontrivialAdjointWeights.mp hχ).2 (h χ hpair),
    fun h χ hpair ↦ by_contra fun hne ↦
      h χ (Derivation.mem_nontrivialAdjointWeights.mpr ⟨?_, hne⟩) hpair⟩
  rintro rfl
  exact hn (by rw [← hpair, DiagonalizableGroup.pairing_one_left])

/-- The sum of the adjoint weight spaces of the cocharacter of `ψ` over the weights satisfying
`p` is the sum of the `D(X)`-weight spaces of the characters `χ` with `p ⟨χ, ψ⟩`. -/
theorem iSup_adjointWeightSpace_cocharacter (ψ : X →* Multiplicative ℤ) (p : ℤ → Prop) :
    ⨆ (n : ℤ) (_ : p n), Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp (π.cocharacter ψ))
        (Multiplicative.ofAdd n) =
      ⨆ (χ) (_ : p (DiagonalizableGroup.pairing χ ψ)), Derivation.adjointWeightSpace π χ := by
  simp_rw [adjointWeightSpace_cocharacter]
  refine le_antisymm (iSup₂_le fun n hn ↦ iSup₂_le fun χ hχ ↦ ?_)
    (iSup₂_le fun χ hχ ↦ ?_)
  · exact le_iSup₂_of_le (f := fun χ (_ : p (DiagonalizableGroup.pairing χ ψ)) ↦
      Derivation.adjointWeightSpace π χ) χ (hχ ▸ hn) le_rfl
  · exact le_iSup₂_of_le (DiagonalizableGroup.pairing χ ψ) hχ (le_iSup₂_of_le χ rfl le_rfl)

/-- The Lie algebra of the dynamic parabolic subgroup of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ ≥ 0`. -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule
    (ψ : X →* Multiplicative ℤ) :
    ((Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).lieSubalgebra
        (B := R)).toSubmodule =
      (⨆ (χ) (_ : 0 ≤ DiagonalizableGroup.pairing χ ψ), Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule,
    iSup_adjointWeightSpace_cocharacter π ψ (0 ≤ ·)]

/-- The Lie algebra of the dynamic unipotent subgroup of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ > 0`. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule
    (ψ : X →* Multiplicative ℤ) :
    ((π.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule =
      (⨆ (χ) (_ : 0 < DiagonalizableGroup.pairing χ ψ), Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    iSup_adjointWeightSpace_cocharacter π ψ (0 < ·)]

end Tangent

section LeviTangent

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (π : H →ₐc[R] MonoidAlgebra R X)

/-- The Lie algebra of the dynamic Levi subgroup of the cocharacter of `ψ` is the sum of the
`D(X)`-weight spaces of the characters `χ` with `⟨χ, ψ⟩ = 0`. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule
    (ψ : X →* Multiplicative ℤ) :
    ((Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)).lieSubalgebra (B := R)).toSubmodule =
      (⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = 0), Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  -- Lift the character group of `𝔾ₘ` to the universe of `H`, where the Lie algebra of a
  -- centralizer is computed.
  let q : X →* ULift.{u} (Multiplicative ℤ) := MulEquiv.ulift.symm.toMonoidHom.comp ψ
  have hq : MonoidAlgebra.mapDomainBialgHom R q =
      (MonoidAlgebra.mapDomainBialgHom R MulEquiv.ulift.symm.toMonoidHom).comp
        (MonoidAlgebra.mapDomainBialgHom R ψ) :=
    MonoidAlgebra.mapDomainBialgHom_comp _ _
  have hψ : MonoidAlgebra.mapDomainBialgHom R ψ =
      (MonoidAlgebra.mapDomainBialgHom R MulEquiv.ulift.toMonoidHom).comp
        (MonoidAlgebra.mapDomainBialgHom R q) := by
    rw [← MonoidAlgebra.mapDomainBialgHom_comp]
    congr 1
  have hZ : BialgHom.centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R ψ).comp π) =
      BialgHom.centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R q).comp π) := by
    apply le_antisymm
    · rw [hψ, BialgHom.comp_assoc]
      exact BialgHom.centralizerHopfIdeal_comp_le _ _
    · rw [hq, BialgHom.comp_assoc]
      exact BialgHom.centralizerHopfIdeal_comp_le _ _
  rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    toMultiplicativeBialgEquiv_comp_cocharacter, hZ,
    BialgHom.lieSubalgebra_centralizerHopfIdeal_mapDomainBialgHom_comp_toSubmodule]
  congr 1
  refine iSup_congr fun χ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [MonoidHom.mem_ker, DiagonalizableGroup.pairing_def]
  simp [q]

end LeviTangent

end BialgHom

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- A chosen split maximal torus lies in the dynamic Levi subgroup of each of its
cocharacters. -/
theorem leviDefiningHopfIdeal_cocharacter_le_definingIdeal (T : SplitMaximalTorus R H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤ T.definingIdeal :=
  fun _ hx ↦ (T.mem_definingIdeal _).mpr <| (HopfIdeal.mem_kerOfSurjective _ T.surjective).mp <|
    BialgHom.leviDefiningHopfIdeal_cocharacter_le_kerOfSurjective _ T.surjective ψ hx

end TauCeti.SplitMaximalTorus
