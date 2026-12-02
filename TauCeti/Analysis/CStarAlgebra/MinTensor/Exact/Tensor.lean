/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Assoc
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Matrix

/-!
# Exactness passes to minimal tensor products

If `A` and `B` are exact C*-algebras, so is `A ⊗min B`. Let `J` be a closed ideal of `D`.
Through the associator
`(A ⊗min B) ⊗min D ≃ A ⊗min (B ⊗min D)` (`TauCeti.MinTensorProduct.assoc`, natural by
`TauCeti.MinTensorProduct.assoc_map`), the sequence for `A ⊗min B` becomes

`A ⊗min (B ⊗min J) → A ⊗min (B ⊗min D) → A ⊗min (B ⊗min (D/J))`.

Let `I` be the kernel of `B ⊗min D → B ⊗min (D/J)`, a closed ideal of `B ⊗min D`. Since
`B ⊗min (D/J)` contains `(B ⊗min D)/I` injectively and the minimal tensor product preserves
injectivity, the kernel of the second map is the kernel of
`A ⊗min (B ⊗min D) → A ⊗min ((B ⊗min D)/I)`, which is the image of `A ⊗min I` by exactness
of `A`. By exactness of `B`, the map `B ⊗min J → B ⊗min D` is a star isomorphism onto `I`
(`TauCeti.MinTensorProduct.minTensorIdealEquivKer`), so `A ⊗min I` is the image of
`A ⊗min (B ⊗min J)`.

With `M_n(A) ≅ M_n(ℂ) ⊗min A` (`TauCeti.MinTensorProduct.cstarMatrixEquiv`) and exactness of
`M_n(ℂ)` (`TauCeti.CStarAlgebra.isExact_cstarMatrix_complex`), matrix algebras over exact
C*-algebras are exact.

## Main declarations

* `TauCeti.MinTensorProduct.minTensorIdealEquivKer`: for exact `B`, the star isomorphism of
  `B ⊗min J` with the kernel of `B ⊗min D → B ⊗min (D/J)`.

## Main statements

* `TauCeti.CStarAlgebra.IsExact.minTensorProduct`: `A ⊗min B` is exact when `A` and `B` are.
* `TauCeti.CStarAlgebra.IsExact.cstarMatrix`: `M_n(A)` is exact when `A` is.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.6.6 (exactness).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

universe u v w

namespace TauCeti

namespace MinTensorProduct

open TwoSidedIdeal.Quotient (mkStarAlgHom)

variable {B D : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
  (J : TwoSidedIdeal D) [IsClosed (J : Set D)]

/-- The corestriction of `B ⊗min J → B ⊗min D` to the kernel of `B ⊗min D → B ⊗min (D/J)`. -/
def minTensorIdealToKer : MinTensorProduct B J →⋆ₙₐ[ℂ]
    TwoSidedIdeal.ker (map (NonUnitalStarAlgHom.id ℂ B) (mkStarAlgHom J)) :=
  (TwoSidedIdeal.toNonUnitalStarSubalgebraEquiv _).symm.toNonUnitalStarAlgHom.comp
    ((map (NonUnitalStarAlgHom.id ℂ B) J.starAlgHom).codRestrict _ fun y ↦
      (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).2 <|
        (TwoSidedIdeal.mem_ker _).2 (map_mkStarAlgHom_map_starAlgHom_eq_zero J y))

@[simp]
theorem coe_minTensorIdealToKer_apply (y : MinTensorProduct B J) :
    (minTensorIdealToKer J y : MinTensorProduct B D) =
      map (NonUnitalStarAlgHom.id ℂ B) J.starAlgHom y := by
  simp [minTensorIdealToKer]

theorem minTensorIdealToKer_bijective [CStarAlgebra.IsExact.{w} B] {D : Type w}
    [NonUnitalCStarAlgebra D] (J : TwoSidedIdeal D) [IsClosed (J : Set D)] :
    Function.Bijective (minTensorIdealToKer (B := B) J) := by
  refine ⟨fun y y' h ↦ map_injective_right J.starAlgHom_injective ?_, fun x ↦ ?_⟩
  · simpa using congrArg Subtype.val h
  · obtain ⟨y, hy⟩ := (CStarAlgebra.IsExact.exact_map (A := B) D J x).1
      ((TwoSidedIdeal.mem_ker _).1 x.property)
    exact ⟨y, Subtype.ext ((coe_minTensorIdealToKer_apply J y).trans hy)⟩

/-- For exact `B`, the map `B ⊗min J → B ⊗min D` is a star isomorphism onto the kernel of
`B ⊗min D → B ⊗min (D/J)`. -/
def minTensorIdealEquivKer [CStarAlgebra.IsExact.{w} B] {D : Type w} [NonUnitalCStarAlgebra D]
    (J : TwoSidedIdeal D) [IsClosed (J : Set D)] : MinTensorProduct B J ≃⋆ₐ[ℂ]
      TwoSidedIdeal.ker (map (NonUnitalStarAlgHom.id ℂ B) (mkStarAlgHom J)) :=
  StarAlgEquiv.ofBijective (minTensorIdealToKer J) (minTensorIdealToKer_bijective J)

@[simp]
theorem coe_minTensorIdealEquivKer_apply [CStarAlgebra.IsExact.{w} B] {D : Type w}
    [NonUnitalCStarAlgebra D] (J : TwoSidedIdeal D) [IsClosed (J : Set D)]
    (y : MinTensorProduct B J) :
    (minTensorIdealEquivKer J y : MinTensorProduct B D) =
      map (NonUnitalStarAlgHom.id ℂ B) J.starAlgHom y := by
  simp [minTensorIdealEquivKer]

end MinTensorProduct

namespace CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **Exactness passes to minimal tensor products**: if `A` and `B` are exact, so is
`A ⊗min B`. Exactness of `A` is used for the algebras `B ⊗min D`, which live in the universe
`max v w`. -/
instance IsExact.minTensorProduct [IsExact.{max v w} A] [IsExact.{w} B] :
    IsExact.{w} (MinTensorProduct A B) := by
  refine isExact_iff.2 fun D _ J _ u hu ↦ ?_
  set φ : MinTensorProduct B D →⋆ₙₐ[ℂ] MinTensorProduct B (D ⧸ J) :=
    map (NonUnitalStarAlgHom.id ℂ B) (mkStarAlgHom J)
  set I := TwoSidedIdeal.ker φ
  -- Transport `u` along the associator: it lies in the kernel of
  -- `A ⊗min (B ⊗min D) → A ⊗min ((B ⊗min D)/I)`.
  have h₁ : map (NonUnitalStarAlgHom.id ℂ A) φ (assoc A B D u) = 0 := by
    have h := assoc_map (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ B)
      (mkStarAlgHom J) u
    rw [map_id, hu, map_zero] at h
    exact h.symm
  have h₂ : map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom I) (assoc A B D u) = 0 := by
    apply map_injective_right φ.quotientKerHom_injective
    rw [map_map, NonUnitalStarAlgHom.comp_id, NonUnitalStarAlgHom.quotientKerHom_comp_mkStarAlgHom,
      h₁, map_zero]
  obtain ⟨v, hv⟩ := (IsExact.exact_map (A := A) _ I _).1 h₂
  -- Pull `v ∈ A ⊗min I` back to `A ⊗min (B ⊗min J)` through `B ⊗min J ≃ I`.
  set e := minTensorIdealEquivKer (B := B) J
  have he : map (NonUnitalStarAlgHom.id ℂ B) J.starAlgHom =
      I.starAlgHom.comp e.toNonUnitalStarAlgHom := by
    ext y
    simp [I, φ, e]
  have hee : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ I := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hw : map (NonUnitalStarAlgHom.id ℂ A) (map (NonUnitalStarAlgHom.id ℂ B) J.starAlgHom)
      (map (NonUnitalStarAlgHom.id ℂ A) e.symm.toNonUnitalStarAlgHom v) = assoc A B D u := by
    rw [map_map, NonUnitalStarAlgHom.comp_id, he, NonUnitalStarAlgHom.comp_assoc, hee,
      NonUnitalStarAlgHom.comp_id, hv]
  refine ⟨(assoc A B J).symm
    (map (NonUnitalStarAlgHom.id ℂ A) e.symm.toNonUnitalStarAlgHom v), ?_⟩
  rw [show NonUnitalStarAlgHom.id ℂ (MinTensorProduct A B) =
      map (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ B) from map_id.symm,
    ← assoc_symm_map, hw, StarAlgEquiv.symm_apply_apply]

/-- **Matrix algebras over exact C*-algebras are exact**: `M_n(A) ≅ M_n(ℂ) ⊗min A`. -/
instance IsExact.cstarMatrix (n : Type*) [Fintype n] [PartialOrder A] [StarOrderedRing A]
    [IsExact.{w} A] : IsExact.{w} (CStarMatrix n n A) := by
  classical
  exact .of_starAlgEquiv (cstarMatrixEquiv n A)

end CStarAlgebra

end TauCeti
