/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod

/-!
# Block-diagonal operators on the direct sum of two Hilbert C⋆-modules

For adjointable maps `T : E → E'` and `U : F → F'` of Hilbert C⋆-modules over `A`, the
block-diagonal map `T ⊕ U : E ⊕ F → E' ⊕ F'`, `(x, y) ↦ (T x, U y)`, is adjointable with adjoint
`T* ⊕ U*`. It is module-compact exactly when `T` and `U` are. Two `⋆`-homomorphisms
`φ : B → L_A(E)` and `ψ : B → L_A(F)` have the direct sum `b ↦ φ b ⊕ ψ b`. The direct sum of modules
is commutative and associative, and a zero summand can be dropped, up to module unitaries.

The direct sum `E ⊕ F` is Mathlib's `C⋆ᵐᵒᵈ(A, E × F)`, whose coordinate inclusions are
`TauCeti.AdjointableMap.inl` and `TauCeti.AdjointableMap.inr`.

## Main declarations

* `TauCeti.AdjointableMap.prodMap T U`: the block-diagonal map, with `adjoint_prodMap`,
  `prodMap_comp_prodMap`, `continuous_prodMap` and its additivity.
* `TauCeti.AdjointableMap.prodMap_mem_compactOperator_iff`: compactness is checked blockwise.
* `TauCeti.AdjointableMap.prodStarHom φ ψ`: the direct sum of two left actions.
* `TauCeti.CStarModuleUnitary.prodCongr`, `prodComm`, `prodAssoc`, `prodUnique`: the unitaries of
  the direct sum.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open WithCStarModule
open scoped WithCStarModule

namespace TauCeti

namespace AdjointableMap

variable {A E E' E'' F F' F'' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A E'] [CStarModule A E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul A E''] [CStarModule A E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A F''] [CStarModule A F'']

/-- The block-diagonal map `T ⊕ U : E ⊕ F → E' ⊕ F'`, `(x, y) ↦ (T x, U y)`. -/
noncomputable def prodMap (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    AdjointableMap A C⋆ᵐᵒᵈ(A, E × F) C⋆ᵐᵒᵈ(A, E' × F') :=
  (inl A E' F').comp (T.comp (inl A E F).adjoint) + (inr A E' F').comp (U.comp (inr A E F).adjoint)

theorem prodMap_def (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    prodMap T U = (inl A E' F').comp (T.comp (inl A E F).adjoint) +
      (inr A E' F').comp (U.comp (inr A E F).adjoint) :=
  (rfl)

@[simp]
theorem prodMap_apply (T : AdjointableMap A E E') (U : AdjointableMap A F F')
    (z : C⋆ᵐᵒᵈ(A, E × F)) : prodMap T U z = (equiv A (E' × F')).symm (T z.1, U z.2) :=
  (equiv A (E' × F')).injective <| Prod.ext (by simp [prodMap_def]) (by simp [prodMap_def])

/-- The adjoint of a block-diagonal map is taken blockwise: `(T ⊕ U)* = T* ⊕ U*`. -/
@[simp]
theorem adjoint_prodMap (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    (prodMap T U).adjoint = prodMap T.adjoint U.adjoint := by
  simp only [prodMap_def, adjoint_add, adjoint_comp, adjoint_adjoint, comp_assoc]

@[simp]
theorem prodMap_comp_prodMap (T' : AdjointableMap A E' E'') (U' : AdjointableMap A F' F'')
    (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    (prodMap T' U').comp (prodMap T U) = prodMap (T'.comp T) (U'.comp U) :=
  ext fun _ ↦ by simp

@[simp]
theorem prodMap_add_prodMap (T T' : AdjointableMap A E E') (U U' : AdjointableMap A F F') :
    prodMap T U + prodMap T' U' = prodMap (T + T') (U + U') :=
  ext fun _ ↦ (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem prodMap_sub_prodMap (T T' : AdjointableMap A E E') (U U' : AdjointableMap A F F') :
    prodMap T U - prodMap T' U' = prodMap (T - T') (U - U') :=
  ext fun _ ↦ (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem neg_prodMap (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    -prodMap T U = prodMap (-T) (-U) :=
  ext fun _ ↦ (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem smul_prodMap (c : ℂ) (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    c • prodMap T U = prodMap (c • T) (c • U) :=
  ext fun _ ↦ (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem prodMap_zero : prodMap (0 : AdjointableMap A E E') (0 : AdjointableMap A F F') = 0 :=
  ext fun _ ↦ (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem prodMap_one : prodMap (1 : AdjointableMap A E E) (1 : AdjointableMap A F F) = 1 :=
  ext fun _ ↦ (equiv A (E × F)).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem prodMap_mul_prodMap (T' T : AdjointableMap A E E) (U' U : AdjointableMap A F F) :
    prodMap T' U' * prodMap T U = prodMap (T' * T) (U' * U) :=
  prodMap_comp_prodMap T' U' T U

@[simp]
theorem star_prodMap (T : AdjointableMap A E E) (U : AdjointableMap A F F) :
    star (prodMap T U) = prodMap (star T) (star U) :=
  adjoint_prodMap T U

/-- The first block of a block-diagonal map. -/
@[simp]
theorem adjoint_inl_comp_prodMap_comp_inl (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    (inl A E' F').adjoint.comp ((prodMap T U).comp (inl A E F)) = T :=
  ext fun _ ↦ by simp

/-- The second block of a block-diagonal map. -/
@[simp]
theorem adjoint_inr_comp_prodMap_comp_inr (T : AdjointableMap A E E') (U : AdjointableMap A F F') :
    (inr A E' F').adjoint.comp ((prodMap T U).comp (inr A E F)) = U :=
  ext fun _ ↦ by simp

/-- A block-diagonal map determines its blocks. -/
@[simp]
theorem prodMap_inj {T T' : AdjointableMap A E E'} {U U' : AdjointableMap A F F'} :
    prodMap T U = prodMap T' U' ↔ T = T' ∧ U = U' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← adjoint_inl_comp_prodMap_comp_inl T U, h, adjoint_inl_comp_prodMap_comp_inl]
  · rw [← adjoint_inr_comp_prodMap_comp_inr T U, h, adjoint_inr_comp_prodMap_comp_inr]

/-- A block-diagonal map is module-compact if and only if both blocks are. -/
@[simp]
theorem prodMap_mem_compactOperator_iff {T : AdjointableMap A E E'}
    {U : AdjointableMap A F F'} :
    prodMap T U ∈ compactOperator A C⋆ᵐᵒᵈ(A, E × F) C⋆ᵐᵒᵈ(A, E' × F') ↔
      T ∈ compactOperator A E E' ∧ U ∈ compactOperator A F F' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hT, hU⟩ ↦ ?_⟩
  · rw [← adjoint_inl_comp_prodMap_comp_inl T U]
    exact comp_mem_compactOperator_left _ (comp_mem_compactOperator_right h _)
  · rw [← adjoint_inr_comp_prodMap_comp_inr T U]
    exact comp_mem_compactOperator_left _ (comp_mem_compactOperator_right h _)
  · rw [prodMap_def]
    exact add_mem (comp_mem_compactOperator_left _ (comp_mem_compactOperator_right hT _))
      (comp_mem_compactOperator_left _ (comp_mem_compactOperator_right hU _))

/-- The block-diagonal map depends continuously on its blocks. -/
@[fun_prop]
theorem continuous_prodMap : Continuous fun p : AdjointableMap A E E' × AdjointableMap A F F' ↦
    prodMap p.1 p.2 := by
  simp only [prodMap_def]
  exact (continuous_comp.comp (continuous_const.prodMk
    (continuous_comp.comp (continuous_fst.prodMk continuous_const)))).add
      (continuous_comp.comp (continuous_const.prodMk
        (continuous_comp.comp (continuous_snd.prodMk continuous_const))))

/-- The direct sum `b ↦ φ b ⊕ ψ b` of two `⋆`-homomorphisms into adjointable operators. -/
noncomputable def prodStarHom {B : Type*} [NonUnitalNonAssocSemiring B] [Star B] [Module ℂ B]
    (φ : B →⋆ₙₐ[ℂ] AdjointableMap A E E) (ψ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) :
    B →⋆ₙₐ[ℂ] AdjointableMap A C⋆ᵐᵒᵈ(A, E × F) C⋆ᵐᵒᵈ(A, E × F) where
  toFun b := prodMap (φ b) (ψ b)
  map_smul' c b := by simp
  map_zero' := by simp
  map_add' b b' := by simp
  map_mul' b b' := by simp
  map_star' b := by simp [map_star]

@[simp]
theorem prodStarHom_apply {B : Type*} [NonUnitalNonAssocSemiring B] [Star B] [Module ℂ B]
    (φ : B →⋆ₙₐ[ℂ] AdjointableMap A E E) (ψ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) (b : B) :
    prodStarHom φ ψ b = prodMap (φ b) (ψ b) :=
  (rfl)

end AdjointableMap

namespace CStarModuleUnitary

variable {A E E' F F' G : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A E'] [CStarModule A E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- The direct sum `(x, y) ↦ (U x, V y)` of two module unitaries. -/
noncomputable def prodCongr (U : CStarModuleUnitary A E E') (V : CStarModuleUnitary A F F') :
    CStarModuleUnitary A C⋆ᵐᵒᵈ(A, E × F) C⋆ᵐᵒᵈ(A, E' × F') :=
  ofSurjective (AdjointableMap.prodMap U.toAdjointableMap V.toAdjointableMap)
    (fun z ↦ ⟨(equiv A (E × F)).symm (U.symm z.1, V.symm z.2),
      (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)⟩)
    (fun x y ↦ by simp [prod_inner])

@[simp]
theorem prodCongr_apply (U : CStarModuleUnitary A E E') (V : CStarModuleUnitary A F F')
    (z : C⋆ᵐᵒᵈ(A, E × F)) : prodCongr U V z = (equiv A (E' × F')).symm (U z.1, V z.2) :=
  (ofSurjective_apply ..).trans (by simp)

@[simp]
theorem symm_prodCongr (U : CStarModuleUnitary A E E') (V : CStarModuleUnitary A F F') :
    (prodCongr U V).symm = prodCongr U.symm V.symm :=
  ext fun z ↦ (symm_apply_eq _).2 <|
    (equiv A (E' × F')).injective <| Prod.ext (by simp) (by simp)

/-- Conjugation by a direct sum of module unitaries acts blockwise. -/
@[simp]
theorem conjStarAlgEquiv_prodCongr_prodMap (U : CStarModuleUnitary A E E')
    (V : CStarModuleUnitary A F F') (T : AdjointableMap A E E) (T' : AdjointableMap A F F) :
    (prodCongr U V).conjStarAlgEquiv (.prodMap T T') =
      .prodMap (U.conjStarAlgEquiv T) (V.conjStarAlgEquiv T') :=
  AdjointableMap.ext fun _ ↦ by simp

variable (A E F G) in
/-- The exchange `(x, y) ↦ (y, x)` of the two summands. -/
noncomputable def prodComm : CStarModuleUnitary A C⋆ᵐᵒᵈ(A, E × F) C⋆ᵐᵒᵈ(A, F × E) :=
  ofSurjective (fun z ↦ (equiv A (F × E)).symm (z.2, z.1))
    (fun z ↦ ⟨(equiv A (E × F)).symm (z.2, z.1),
      (equiv A (F × E)).injective <| Prod.ext (by simp) (by simp)⟩)
    (fun x y ↦ by simp [prod_inner, add_comm])

@[simp]
theorem prodComm_apply (z : C⋆ᵐᵒᵈ(A, E × F)) :
    prodComm A E F z = (equiv A (F × E)).symm (z.2, z.1) :=
  ofSurjective_apply ..

@[simp]
theorem symm_prodComm : (prodComm A E F).symm = prodComm A F E :=
  ext fun z ↦ (symm_apply_eq _).2 <|
    (equiv A (F × E)).injective <| Prod.ext (by simp) (by simp)

@[simp]
theorem conjStarAlgEquiv_prodComm_prodMap (T : AdjointableMap A E E) (U : AdjointableMap A F F) :
    (prodComm A E F).conjStarAlgEquiv (.prodMap T U) = .prodMap U T :=
  AdjointableMap.ext fun _ ↦ by simp

variable (A E F G) in
/-- The associativity unitary `((x, y), z) ↦ (x, (y, z))` of the direct sum. -/
noncomputable def prodAssoc :
    CStarModuleUnitary A C⋆ᵐᵒᵈ(A, C⋆ᵐᵒᵈ(A, E × F) × G) C⋆ᵐᵒᵈ(A, E × C⋆ᵐᵒᵈ(A, F × G)) :=
  ofSurjective
    (fun z ↦ (equiv A (E × C⋆ᵐᵒᵈ(A, F × G))).symm (z.1.1, (equiv A (F × G)).symm (z.1.2, z.2)))
    (fun z ↦ ⟨(equiv A (C⋆ᵐᵒᵈ(A, E × F) × G)).symm
      ((equiv A (E × F)).symm (z.1, z.2.1), z.2.2),
        (equiv A _).injective <| Prod.ext (by simp)
          ((equiv A _).injective <| Prod.ext (by simp) (by simp))⟩)
    (fun x y ↦ by simp [prod_inner, add_assoc])

@[simp]
theorem prodAssoc_apply (z : C⋆ᵐᵒᵈ(A, C⋆ᵐᵒᵈ(A, E × F) × G)) :
    prodAssoc A E F G z =
      (equiv A (E × C⋆ᵐᵒᵈ(A, F × G))).symm (z.1.1, (equiv A (F × G)).symm (z.1.2, z.2)) :=
  ofSurjective_apply ..

@[simp]
theorem symm_prodAssoc_apply (z : C⋆ᵐᵒᵈ(A, E × C⋆ᵐᵒᵈ(A, F × G))) :
    (prodAssoc A E F G).symm z = (equiv A (C⋆ᵐᵒᵈ(A, E × F) × G)).symm
      ((equiv A (E × F)).symm (z.1, z.2.1), z.2.2) :=
  (symm_apply_eq _).2 <| (equiv A _).injective <| Prod.ext (by simp)
    ((equiv A _).injective <| Prod.ext (by simp) (by simp))

@[simp]
theorem conjStarAlgEquiv_prodAssoc_prodMap (T : AdjointableMap A E E) (U : AdjointableMap A F F)
    (V : AdjointableMap A G G) :
    (prodAssoc A E F G).conjStarAlgEquiv (.prodMap (.prodMap T U) V) =
      .prodMap T (.prodMap U V) :=
  AdjointableMap.ext fun _ ↦ by simp

variable (A E F) in
/-- A zero summand can be dropped: `(x, 0) ↦ x` is a module unitary `E ⊕ F → E` when `F = 0`. This
is the module unitary underlying `Equiv.prodUnique`. -/
noncomputable def prodUnique [Subsingleton F] :
    CStarModuleUnitary A C⋆ᵐᵒᵈ(A, E × F) E :=
  ofSurjective (fun z ↦ z.1) (fun x ↦ ⟨(equiv A (E × F)).symm (x, 0), by simp⟩)
    (fun x y ↦ by
      rw [prod_inner, Subsingleton.elim x.2 0, CStarModule.inner_zero_left, add_zero])

@[simp]
theorem prodUnique_apply [Subsingleton F] (z : C⋆ᵐᵒᵈ(A, E × F)) :
    prodUnique A E F z = z.1 :=
  ofSurjective_apply ..

@[simp]
theorem symm_prodUnique_apply [Subsingleton F] (x : E) :
    (prodUnique A E F).symm x = (equiv A (E × F)).symm (x, 0) :=
  (symm_apply_eq _).2 <| by simp

@[simp]
theorem conjStarAlgEquiv_prodUnique_prodMap [Subsingleton F] (T : AdjointableMap A E E)
    (U : AdjointableMap A F F) :
    (prodUnique A E F).conjStarAlgEquiv (.prodMap T U) = T :=
  AdjointableMap.ext fun _ ↦ by simp

end CStarModuleUnitary

end TauCeti
