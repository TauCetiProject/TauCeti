/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.SeparableDegree
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber

/-!
# The kernel of a finite homomorphism on points over a separable closure

Let `φ : A ⟶ B` be a finite homomorphism of abelian varieties over a field `K`, for instance an
isogeny, and let `L` be an extension of `K`. The Galois module `A(Lˢ)[φ]`, here `KerCoeff L φ`, is
finite, which is what finiteness theorems in Galois cohomology ask of a coefficient module. If `φ`
is smooth, for instance an isogeny over a field of characteristic zero, it has `deg φ` elements.

## Main results

* `AbelianVariety.kerMapHomEquivKerCoeff`: `A(Lˢ)[φ]` is the kernel of `φ` on the points `A(Lˢ)`.
* `AbelianVariety.natCard_kerCoeff_eq_deg`: for `φ` smooth, for instance étale, `A(Lˢ)[φ]`
  has `deg φ` elements.
* `AbelianVariety.finite_kerCoeff`: for `φ` finite, `A(Lˢ)[φ]` is finite.
* `AbelianVariety.finite_kerCoeff_of_comp_eq_mulBy`: `A(Lˢ)[φ]` is finite for every `φ` that divides
  some `[n]` with `n ≠ 0`.
* `AbelianVariety.pointCoeffMap_mem_range_pointCoeffBaseChange_iff_of_formallyUnramified`: for `φ`
  unramified, a point of `A(Mˢ)` comes from `Lˢ` exactly when its image under `φ` does, for every
  extension `M` of `L`.
* `AbelianVariety.kerCoeffBaseChange_bijective_of_formallyUnramified`: for `φ` unramified,
  `A(Lˢ)[φ] → A(Mˢ)[φ]` is bijective.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
  (φ : A ⟶ B)

/-- The Galois module `A(Lˢ)[φ]` is the kernel of `φ` on the group of points `A(Lˢ)`. -/
noncomputable def kerMapHomEquivKerCoeff :
    (Points.mapHom (SeparableClosure L) φ).ker ≃+ KerCoeff L φ :=
  (A.pointCoeffEquiv L).kerEquivOfComp (ψ := (pointCoeffMap L φ).toAddMonoidHom)
    (B.pointCoeffEquiv L) (pointCoeffMap_pointCoeffEquiv φ)

@[simp]
theorem coe_kerMapHomEquivKerCoeff_apply (P : (Points.mapHom (SeparableClosure L) φ).ker) :
    (kerMapHomEquivKerCoeff L φ P : A.PointCoeff L) = A.pointCoeffEquiv L P := by
  rw [kerMapHomEquivKerCoeff]
  exact AddEquiv.coe_kerEquivOfComp_apply _ _ _ P

@[simp]
theorem coe_kerMapHomEquivKerCoeff_symm_apply (P : KerCoeff L φ) :
    ((kerMapHomEquivKerCoeff L φ).symm P : A.Points (SeparableClosure L)) =
      (A.pointCoeffEquiv L).symm P := by
  rw [kerMapHomEquivKerCoeff]
  exact AddEquiv.coe_kerEquivOfComp_symm_apply _ _ _ P

/-- **The kernel of a smooth homomorphism on `A(Lˢ)` has as many elements as the degree.** This
applies in particular to étale homomorphisms. If `φ` is not an isogeny, the degree is `0` and the
kernel is infinite. -/
theorem natCard_kerCoeff_eq_deg [Smooth (Hom.toSchemeHom φ)] :
    Nat.card (KerCoeff L φ) = deg φ :=
  (Nat.card_congr (kerMapHomEquivKerCoeff L φ).toEquiv).symm.trans
    (natCard_ker_mapHom_eq_deg φ (SeparableClosure L))

/-- **The kernel of a finite homomorphism on `A(Lˢ)` is finite**, in every characteristic. This
applies in particular to isogenies. -/
theorem finite_kerCoeff [IsFinite (Hom.toSchemeHom φ)] : Finite (KerCoeff L φ) :=
  (kerMapHomEquivKerCoeff L φ).toEquiv.finite_iff.mp
    (Points.finite_ker_mapHom φ (SeparableClosure L))

variable {φ} in
/-- **The kernel on `A(Lˢ)` of a homomorphism that divides `[n]` is finite**, for `n ≠ 0`. -/
theorem finite_kerCoeff_of_comp_eq_mulBy {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (KerCoeff L φ) := by
  have : IsFinite (Hom.toSchemeHom φ ≫ Hom.toSchemeHom ψ) := by
    rw [← Hom.toSchemeHom_comp, h]
    exact (isIsogeny_mulBy A hn).isFinite
  have : IsFinite (Hom.toSchemeHom φ) := .of_comp _ (Hom.toSchemeHom ψ)
  exact finite_kerCoeff L φ

variable {L φ} in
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

variable {L φ} in
/-- **The kernel of an unramified homomorphism on points does not grow under extension of separably
closed fields**: for `φ` unramified, for instance étale, and any extension `M` of `L`, the map
`A(Lˢ)[φ] → A(Mˢ)[φ]` is bijective. -/
theorem kerCoeffBaseChange_bijective_of_formallyUnramified
    [FormallyUnramified (Hom.toSchemeHom φ)] {M : Type u} [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M) :
    Function.Bijective (kerCoeffBaseChange φ τ) := by
  refine ⟨kerCoeffBaseChange_injective τ, fun ⟨P, hP⟩ ↦ ?_⟩
  have hP' : pointCoeffMap M φ P = 0 := by
    rwa [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass] at hP
  obtain ⟨Q, hQ⟩ := (pointCoeffMap_mem_range_pointCoeffBaseChange_iff_of_formallyUnramified τ).1
    ⟨0, by rw [map_zero, hP']⟩
  have hQ' : pointCoeffMap L φ Q = 0 := B.pointCoeffBaseChange_injective τ <| by
    rw [pointCoeffBaseChange_pointCoeffMap, hQ, hP', map_zero]
  exact ⟨⟨Q, by rwa [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass]⟩,
    Subtype.ext ((coe_kerCoeffBaseChange τ _).trans hQ)⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
