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
import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber

/-!
# The kernel of an isogeny on points over a separable closure

Let `φ : A ⟶ B` be an isogeny of abelian varieties over a field `K`, and let `L` be an extension of
`K`. The Galois module `A(Lˢ)[φ]`, here `KerCoeff L φ`, is finite, which is what finiteness theorems
in Galois cohomology ask of a coefficient module. If `φ` is étale, for instance if `K` has
characteristic zero, it has `deg φ` elements.

## Main results

* `AbelianVariety.IsIsogeny.natCard_kerCoeff_eq_deg`: for `φ` étale, `A(Lˢ)[φ]` has `deg φ`
  elements.
* `AbelianVariety.IsIsogeny.finite_kerCoeff`: `A(Lˢ)[φ]` is finite.
* `AbelianVariety.finite_kerCoeff_of_comp_eq_mulBy`: `A(Lˢ)[φ]` is finite for every `φ` that divides
  some `[n]` with `n ≠ 0`.
* `AbelianVariety.kerCoeffBaseChange_bijective_of_etale`: for `φ` étale, `A(Lˢ)[φ] → A(Mˢ)[φ]` is
  bijective for every extension `M` of `L`.
* `AbelianVariety.pointCoeffMap_mem_range_pointCoeffBaseChange_iff_of_etale`: for `φ` étale, a point
  of `A(Mˢ)` comes from `Lˢ` exactly when its image under `φ` does.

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
  -- the points of the kernel lie above the zero point of `B`
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure L))))
  have := (Hom.toSchemeHom φ).finite_comp_eq (1 : T ⟶ B.toOver).left
  let F (P : KerCoeff L φ) : {x : Spec (.of (SeparableClosure L)) ⟶ A.toScheme //
      x ≫ Hom.toSchemeHom φ = (1 : T ⟶ B.toOver).left} :=
    ⟨((A.pointCoeffEquiv L).symm (P : A.PointCoeff L)).toMul.left, by
      have hP : pointCoeffMap L φ (P : A.PointCoeff L) = 0 := P.property
      have h := congrArg (fun Q ↦ ((B.pointCoeffEquiv L).symm Q).toMul.left) hP
      simpa only [pointCoeffEquiv_symm_pointCoeffMap, Points.toMul_mapHom, Over.comp_left,
        map_zero, toMul_zero] using h⟩
  exact Finite.of_injective F fun P Q h ↦ Subtype.ext <| (A.pointCoeffEquiv L).symm.injective <|
    Additive.toMul.injective <| Over.OverMorphism.ext (congrArg Subtype.val h)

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
/-- **The kernel of an étale homomorphism on points does not grow under extension of separably
closed fields**: for `φ` étale and any extension `M` of `L`, the map `A(Lˢ)[φ] → A(Mˢ)[φ]` is
bijective. -/
theorem kerCoeffBaseChange_bijective_of_etale [Etale (Hom.toSchemeHom φ)]
    {M : Type u} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (τ : SeparableClosure L →ₐ[L] SeparableClosure M) :
    Function.Bijective (kerCoeffBaseChange φ τ) := by
  have hφ := isIsogeny_of_etale φ
  -- the map is injective, and both groups have `deg φ` elements
  have := hφ.finite_kerCoeff M
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨kerCoeffBaseChange_injective τ, by
    rw [hφ.natCard_kerCoeff_eq_deg L, hφ.natCard_kerCoeff_eq_deg M]⟩

variable {L} in
/-- **Étale homomorphisms detect the points that come from `Lˢ`.** For `φ` étale, a point `P` of
`A(Mˢ)` comes from `Lˢ` along `τ` if and only if `φ(P)` does. -/
theorem pointCoeffMap_mem_range_pointCoeffBaseChange_iff_of_etale
    [Etale (Hom.toSchemeHom φ)] {M : Type u} [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M) {P : A.PointCoeff M} :
    pointCoeffMap M φ P ∈ (B.pointCoeffBaseChange τ).range ↔
      P ∈ (A.pointCoeffBaseChange τ).range := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦
    ⟨pointCoeffMap L φ R, by rw [pointCoeffBaseChange_pointCoeffMap, hR]⟩⟩
  -- `φ` is surjective on points over `Lˢ`, and its kernel on `A(Mˢ)` comes from `Lˢ`
  obtain ⟨S, rfl⟩ := pointCoeffMap_surjective L φ R
  rw [pointCoeffBaseChange_pointCoeffMap] at hR
  have hker : P - A.pointCoeffBaseChange τ S ∈
      (pointCoeffMap M φ : A.PointCoeff M →+ B.PointCoeff M).ker := by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, map_sub, hR, sub_self]
  obtain ⟨T, hT⟩ := (kerCoeffBaseChange_bijective_of_etale τ).2 ⟨_, hker⟩
  have hT' : A.pointCoeffBaseChange τ (T : A.PointCoeff L) = P - A.pointCoeffBaseChange τ S := by
    rw [← coe_kerCoeffBaseChange, hT]
  exact ⟨T + S, by rw [map_add, hT', sub_add_cancel]⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
