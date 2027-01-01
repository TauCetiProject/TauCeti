/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber

/-!
# The kernel of a homomorphism on points over a separable closure

Let `φ : A ⟶ B` be a finite homomorphism of abelian varieties over a field `K`, for instance an
isogeny, and let `L` be an extension of `K`. The Galois module `A(Lˢ)[φ]`, here `KerCoeff L φ`, is
finite, which is what finiteness theorems in Galois cohomology ask of a coefficient module. If `φ`
is étale, for instance an isogeny over a field of characteristic zero, it has `deg φ` elements.

## Main results

* `AbelianVariety.natCard_kerCoeff_eq_deg`: for `φ` étale, `A(Lˢ)[φ]` has `deg φ`
  elements.
* `AbelianVariety.finite_kerCoeff_of_isFinite`: `A(Lˢ)[φ]` is finite for every finite `φ`.
* `AbelianVariety.finite_kerCoeff_of_comp_eq_mulBy`: `A(Lˢ)[φ]` is finite for every `φ` that divides
  some `[n]` with `n ≠ 0`.
* `AbelianVariety.pointCoeffMap_mem_range_pointCoeffBaseChange_iff_of_formallyUnramified`: for `φ`
  unramified, for instance étale, a point of `A(Mˢ)` comes from `Lˢ` exactly when its image under
  `φ` does, for every extension `M` of `L`.
* `AbelianVariety.kerCoeffBaseChange_bijective_of_formallyUnramified`: for such `φ`, the map
  `A(Lˢ)[φ] → A(Mˢ)[φ]` is bijective.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {φ : A ⟶ B} (L : Type u) [Field L]
  [Algebra K L]

variable (φ) in
/-- **The kernel of an étale homomorphism on `A(Lˢ)` has as many elements as the degree.** An étale
homomorphism is an isogeny, by `isIsogeny_of_etale`. -/
theorem natCard_kerCoeff_eq_deg [Etale (Hom.toSchemeHom φ)] :
    Nat.card (KerCoeff L φ) = deg φ := by
  rw [← (isIsogeny_of_etale φ).natCard_ker_eq_deg (SeparableClosure L),
    ← Nat.card_congr (kerMapHomEquivKerCoeff L φ).toEquiv]
  refine Nat.card_congr (Additive.toMul.subtypeEquiv fun P ↦ ?_)
  rw [AddMonoidHom.mem_ker, MonoidHom.mem_ker, IsMonHom.monoidHom_apply, ← Points.toMul_mapHom,
    toMul_eq_one]

variable (φ) in
/-- **The kernel of a finite homomorphism on `A(Lˢ)` is finite**, in every characteristic. This
applies to isogenies and to closed immersions. -/
theorem finite_kerCoeff_of_isFinite [IsFinite (Hom.toSchemeHom φ)] : Finite (KerCoeff L φ) :=
  (kerMapHomEquivKerCoeff L φ).toEquiv.finite_iff.mp
    (Points.finite_ker_mapHom φ (SeparableClosure L))

/-- **The kernel on `A(Lˢ)` of a homomorphism that divides `[n]` is finite**, for `n ≠ 0`. -/
theorem finite_kerCoeff_of_comp_eq_mulBy {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (KerCoeff L φ) := by
  -- `φ` is finite, since `φ ≫ ψ = [n]` is
  have := (isIsogeny_mulBy A hn).isFinite
  have := isProper_toSchemeHom ψ
  have : IsFinite (Hom.toSchemeHom φ ≫ Hom.toSchemeHom ψ) := by
    rwa [← Hom.toSchemeHom_comp, h]
  have : IsFinite (Hom.toSchemeHom φ) := .of_comp _ (Hom.toSchemeHom ψ)
  exact finite_kerCoeff_of_isFinite φ L

variable {L} in
/-- **Unramified homomorphisms detect the points that come from `Lˢ`.** For `φ` unramified, for
instance étale, a point `P` of `A(Mˢ)` comes from `Lˢ` along `τ` if and only if `φ(P)` does. -/
theorem pointCoeffMap_mem_range_pointCoeffBaseChange_iff_of_formallyUnramified
    [FormallyUnramified (Hom.toSchemeHom φ)] {M : Type u} [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M) {P : A.PointCoeff M} :
    pointCoeffMap M φ P ∈ (B.pointCoeffBaseChange τ).range ↔
      P ∈ (A.pointCoeffBaseChange τ).range := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦
    ⟨pointCoeffMap L φ R, by rw [pointCoeffBaseChange_pointCoeffMap, hR]⟩⟩
  obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv M).surjective P
  obtain ⟨R, rfl⟩ := (B.pointCoeffEquiv L).surjective R
  rw [pointCoeffBaseChange_pointCoeffEquiv, pointCoeffMap_pointCoeffEquiv] at hR
  obtain ⟨Q, hQ⟩ := Points.mem_range_map_of_mapHom_eq_map φ (τ.restrictScalars K)
    ((B.pointCoeffEquiv M).injective hR).symm
  exact ⟨A.pointCoeffEquiv L Q, by rw [pointCoeffBaseChange_pointCoeffEquiv, hQ]⟩

variable {L} in
/-- **The kernel of an unramified homomorphism on points does not grow under extension of separably
closed fields**: for `φ` unramified, for instance étale, and any extension `M` of `L`, the map
`A(Lˢ)[φ] → A(Mˢ)[φ]` is bijective. -/
theorem kerCoeffBaseChange_bijective_of_formallyUnramified
    [FormallyUnramified (Hom.toSchemeHom φ)] {M : Type u} [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M) :
    Function.Bijective (kerCoeffBaseChange φ τ) := by
  have h : ⇑(kerCoeffBaseChange φ τ) = kerMapHomEquivKerCoeff M φ ∘
      Points.kerMap (τ.restrictScalars K) φ ∘ (kerMapHomEquivKerCoeff L φ).symm :=
    funext fun P ↦ by simpa using
      kerCoeffBaseChange_kerMapHomEquivKerCoeff τ ((kerMapHomEquivKerCoeff L φ).symm P)
  rw [h]
  exact (kerMapHomEquivKerCoeff M φ).bijective.comp
    ((Points.kerMap_bijective_of_formallyUnramified φ _).comp
      (kerMapHomEquivKerCoeff L φ).symm.bijective)

end TauCeti.AlgebraicGeometry.AbelianVariety
