/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber

/-!
# The kernel of an isogeny on points over a separable closure

Let `φ : A ⟶ B` be an isogeny of abelian varieties over a field `K`, and let `L` be an extension of
`K`. The Galois module `A(Lˢ)[φ]`, here `KerCoeff L φ`, is finite, which is what finiteness theorems
in Galois cohomology ask of a coefficient module. If `φ` is étale, for instance if `K` has
characteristic zero, it has `deg φ` elements.

## Main results

* `AbelianVariety.kerMapHomEquivKerCoeff`: `A(Lˢ)[φ]` is the kernel of `φ` on the points `A(Lˢ)`.
* `AbelianVariety.IsIsogeny.natCard_kerCoeff_eq_deg`: for `φ` étale, `A(Lˢ)[φ]` has `deg φ`
  elements.
* `AbelianVariety.IsIsogeny.finite_kerCoeff`: `A(Lˢ)[φ]` is finite.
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
/-- The Galois module `A(Lˢ)[φ]` is the kernel of `φ` on the group of points `A(Lˢ)`. -/
noncomputable def kerMapHomEquivKerCoeff :
    (Points.mapHom (SeparableClosure L) φ).ker ≃+ KerCoeff L φ :=
  (A.pointCoeffEquiv L).kerEquivOfComp (ψ := (pointCoeffMap L φ).toAddMonoidHom)
    (B.pointCoeffEquiv L) (pointCoeffMap_pointCoeffEquiv φ)

variable (φ) in
@[simp]
theorem coe_kerMapHomEquivKerCoeff_apply (P : (Points.mapHom (SeparableClosure L) φ).ker) :
    (kerMapHomEquivKerCoeff φ L P : A.PointCoeff L) = A.pointCoeffEquiv L P := by
  rw [kerMapHomEquivKerCoeff]
  exact AddEquiv.coe_kerEquivOfComp_apply _ _ _ P

variable (φ) in
@[simp]
theorem coe_kerMapHomEquivKerCoeff_symm_apply (P : KerCoeff L φ) :
    ((kerMapHomEquivKerCoeff φ L).symm P : A.Points (SeparableClosure L)) =
      (A.pointCoeffEquiv L).symm P := by
  rw [kerMapHomEquivKerCoeff]
  exact AddEquiv.coe_kerEquivOfComp_symm_apply _ _ _ P

variable {L} (φ) in
/-- The map `A(Lˢ)[φ] → A(Mˢ)[φ]` is extension of scalars on the kernels of `φ` on points. -/
theorem kerCoeffBaseChange_kerMapHomEquivKerCoeff {M : Type u} [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M)
    (P : (Points.mapHom (SeparableClosure L) φ).ker) :
    kerCoeffBaseChange φ τ (kerMapHomEquivKerCoeff φ L P) =
      kerMapHomEquivKerCoeff φ M (Points.kerMap (τ.restrictScalars K) φ P) :=
  Subtype.ext <| by simp [pointCoeffBaseChange_pointCoeffEquiv]

/-- **The kernel of an étale isogeny on `A(Lˢ)` has as many elements as the degree.** -/
theorem IsIsogeny.natCard_kerCoeff_eq_deg (hφ : IsIsogeny φ) [Etale (Hom.toSchemeHom φ)] :
    Nat.card (KerCoeff L φ) = deg φ := by
  rw [← hφ.natCard_ker_eq_deg (SeparableClosure L)]
  refine Nat.card_congr <| ((A.pointCoeffEquiv L).symm.toEquiv.trans Additive.toMul).subtypeEquiv
    fun P ↦ ?_
  have h : (pointCoeffMap L φ P = 0) ↔
      ((A.pointCoeffEquiv L).symm P).toMul ≫ Hom.toOverHom φ = 1 := by
    rw [← Points.toMul_mapHom, ← pointCoeffEquiv_symm_pointCoeffMap, toMul_eq_one,
      map_eq_zero_iff _ (B.pointCoeffEquiv L).symm.injective]
  -- membership in the two kernels is by definition the respective side of `h`
  exact h

/-- **The kernel of an isogeny on `A(Lˢ)` is finite**, in every characteristic. -/
theorem IsIsogeny.finite_kerCoeff (hφ : IsIsogeny φ) : Finite (KerCoeff L φ) := by
  have := hφ.isFinite
  exact (kerMapHomEquivKerCoeff φ L).toEquiv.finite_iff.mp
    (Points.finite_ker_mapHom φ (SeparableClosure L))

/-- **The kernel on `A(Lˢ)` of a homomorphism that divides `[n]` is finite**, for `n ≠ 0`. -/
theorem finite_kerCoeff_of_comp_eq_mulBy {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (KerCoeff L φ) := by
  have := (isIsogeny_mulBy A hn).finite_kerCoeff L
  -- `A[φ]` is contained in `A[n]`
  refine Finite.of_injective (kerCoeffMap L (𝟙 A) ψ (h.trans (Category.id_comp _).symm))
    fun P Q hPQ ↦ Subtype.ext ?_
  have h' := congrArg Subtype.val hPQ
  rwa [coe_kerCoeffMap, coe_kerCoeffMap, pointCoeffMap_id, DistribMulActionHom.id_apply,
    DistribMulActionHom.id_apply] at h'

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
  have h : ⇑(kerCoeffBaseChange φ τ) = kerMapHomEquivKerCoeff φ M ∘
      Points.kerMap (τ.restrictScalars K) φ ∘ (kerMapHomEquivKerCoeff φ L).symm :=
    funext fun P ↦ by simpa using
      kerCoeffBaseChange_kerMapHomEquivKerCoeff φ τ ((kerMapHomEquivKerCoeff φ L).symm P)
  rw [h]
  exact (kerMapHomEquivKerCoeff φ M).bijective.comp
    ((Points.kerMap_bijective_of_formallyUnramified φ _).comp
      (kerMapHomEquivKerCoeff φ L).symm.bijective)

end TauCeti.AlgebraicGeometry.AbelianVariety
