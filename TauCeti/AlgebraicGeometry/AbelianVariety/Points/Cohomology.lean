/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.FieldTheory.GaloisCohomology.EmbeddingIndependence
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Restriction maps on the first Galois cohomology of an abelian variety

Let `A` be an abelian variety over a field `K`, let `K → L → M` be a tower of field extensions, and
let `τ : Lˢ →ₐ[L] Mˢ` be an embedding of separable closures. The map `A(Lˢ) → A(Mˢ)` along `τ` is
equivariant for the map of Galois groups `G_M → G_L` attached to `τ`, so it induces

```text
A.pointRes τ : H¹(G_L, A(Lˢ)) → H¹(G_M, A(Mˢ)),
kerRes φ τ   : H¹(G_L, A(Lˢ)[φ]) → H¹(G_M, A(Mˢ)[φ])
```

for a homomorphism `φ : A ⟶ B`. For a number field `L` and its completion `M` at a place these are
the localization maps of the classical Selmer and Tate–Shafarevich groups. Two embeddings `τ`
differ by an element of `G_L`, which acts trivially on cohomology, so the restriction maps do not
depend on `τ`.

A commutative square `φ ≫ β = α ≫ φ'` of homomorphisms induces a map `A(Lˢ)[φ] → A'(Lˢ)[φ']`,
with which restriction commutes as well.

## Main definitions

* `AbelianVariety.pointRes`: restriction `H¹(G_L, A(Lˢ)) → H¹(G_M, A(Mˢ))`.
* `AbelianVariety.kerRes`: restriction `H¹(G_L, A(Lˢ)[φ]) → H¹(G_M, A(Mˢ)[φ])`.
* `AbelianVariety.kerCoeffMap`: the map `A(Lˢ)[φ] → A'(Lˢ)[φ']` of a commutative square.

## Main results

* `AbelianVariety.pointRes_eq_pointRes` and `AbelianVariety.kerRes_eq_kerRes`: restriction does not
  depend on the embedding of separable closures.
* `AbelianVariety.pointRes_pointRes` and `AbelianVariety.kerRes_kerRes`: restriction is transitive
  in a tower of fields.
* `AbelianVariety.pointRes_explicitCoeff1_pointCoeffMap` and
  `AbelianVariety.pointRes_explicitCoeff1_kerSubtype`: restriction commutes with the maps induced
  by a homomorphism and by the inclusion of its kernel.
* `AbelianVariety.explicitCoeff1_pointCoeffMap_mulBy`: `[n]` acts on `H¹(G_L, A(Lˢ))` as
  multiplication by `n`.
* `AbelianVariety.isAddTorsion_H1_pointCoeff`: `H¹(G_L, A(Lˢ))` is a torsion group.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology

universe u

variable {K : Type u} [Field K] {A B C A' B' A'' B'' : AbelianVariety K}
  {L : Type u} [Field L] [Algebra K L] {M : Type u} [Field M] [Algebra K M]

/-! ### Multiplication by integers and torsion -/

/-- **The endomorphism `[n]` acts on `H¹(G_L, A(Lˢ))` as multiplication by `n`.** -/
@[simp]
theorem explicitCoeff1_pointCoeffMap_mulBy (n : ℤ)
    (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :
    explicitCoeff1 _ _ (pointCoeffMap L (mulBy A n)) continuous_of_discreteTopology x = n • x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff1_mk, ← QuotientAddGroup.mk_zsmul]
    refine congrArg (fun z : Z1 (AbsoluteGaloisGroup L) (A.PointCoeff L) ↦
      (z : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)))
      (Subtype.ext (funext fun σ ↦ ?_))
    exact (cocyclesMap1_apply _ _ _ _ _ _ _ _ c σ).trans (pointCoeffMap_mulBy n (c.val σ))

variable (A L) in
/-- **`H¹(G_L, A(Lˢ))` is a torsion group**: a class is split by a finite extension of `L`, whose
degree kills it. -/
theorem isAddTorsion_H1_pointCoeff :
    IsAddTorsion (H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) := fun x ↦ by
  rw [← (galRepOfModuleH1Equiv ℤ L (A.PointCoeff L)).injective.isOfFinAddOrder_iff
    (f := (galRepOfModuleH1Equiv ℤ L (A.PointCoeff L)).toAddMonoidHom)]
  exact ContinuousCohomology.isAddTorsion_continuousCohomology _ _

/-! ### The maps of kernels induced by commutative squares -/

section Kernels

variable {φ : A ⟶ B} {φ' : A' ⟶ B'} {φ'' : A'' ⟶ B''}

variable (L) in
/-- **The map `A(Lˢ)[φ] → A'(Lˢ)[φ']`** induced by `α : A ⟶ A'`, for a commutative square
`φ ≫ β = α ≫ φ'` of homomorphisms of abelian varieties. -/
def kerCoeffMap (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') :
    KerCoeff L φ →+[AbsoluteGaloisGroup L] KerCoeff L φ' where
  toAddMonoidHom := ((pointCoeffMap L α : A.PointCoeff L →+ A'.PointCoeff L).comp
    (AddSubgroup.subtype _)).codRestrict _ fun P ↦ by
      have hP : pointCoeffMap L φ (P : A.PointCoeff L) = 0 := P.property
      have hsq := DFunLike.congr_fun ((pointCoeffMap_comp (L := L) φ β).symm.trans
        ((congrArg (pointCoeffMap L) h).trans (pointCoeffMap_comp α φ'))) (P : A.PointCoeff L)
      rw [DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply, hP, map_zero] at hsq
      exact hsq.symm
  map_smul' σ P := Subtype.ext (map_smul (pointCoeffMap L α) σ (P : A.PointCoeff L))

/-- `kerCoeffMap L α β h` is the restriction of the map induced by `α` on `A(Lˢ)`. -/
@[simp]
theorem coe_kerCoeffMap (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') (P : KerCoeff L φ) :
    (kerCoeffMap L α β h P : A'.PointCoeff L) = pointCoeffMap L α P :=
  (rfl)

@[simp]
theorem kerCoeffMap_id :
    kerCoeffMap L (𝟙 A) (𝟙 B) ((Category.comp_id φ).trans (Category.id_comp φ).symm) = .id _ :=
  DistribMulActionHom.ext fun P ↦ Subtype.ext <| by
    rw [coe_kerCoeffMap, pointCoeffMap_id, DistribMulActionHom.id_apply,
      DistribMulActionHom.id_apply]

/-- The maps of kernels compose along composable commutative squares. -/
theorem kerCoeffMap_kerCoeffMap (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ')
    (α' : A' ⟶ A'') (β' : B' ⟶ B'') (h' : φ' ≫ β' = α' ≫ φ'') (P : KerCoeff L φ) :
    kerCoeffMap L α' β' h' (kerCoeffMap L α β h P) =
      kerCoeffMap L (α ≫ α') (β ≫ β')
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) P :=
  Subtype.ext <| by
    rw [coe_kerCoeffMap, coe_kerCoeffMap, coe_kerCoeffMap, pointCoeffMap_comp,
      DistribMulActionHom.comp_apply]

/-- The map on the cohomology of kernels induced by a commutative square is compatible with
`H¹(G, A[φ]) → H¹(G, A)`. -/
theorem explicitCoeff1_kerSubtype_kerCoeffMap (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ')
    (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :
    explicitCoeff1 _ _ (pointCoeffMap L φ').kerSubtype continuous_of_discreteTopology
        (explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology x) =
      explicitCoeff1 _ _ (pointCoeffMap L α) continuous_of_discreteTopology
        (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology x) := by
  simp only [explicitCoeff1_eq_explicitMap1]
  refine explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (AddMonoidHom.ext fun P ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass,
    DistribMulActionHom.kerSubtype_apply, coe_kerCoeffMap]

end Kernels

/-! ### Restriction -/

variable [Algebra L M] [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M)

variable (A) in
/-- **Restriction `H¹(G_L, A(Lˢ)) → H¹(G_M, A(Mˢ))`** along an embedding `τ : Lˢ →ₐ[L] Mˢ` of
separable closures: pullback along `G_M → G_L` and `A(Lˢ) → A(Mˢ)`. It does not depend on `τ`
(`AbelianVariety.pointRes_eq_pointRes`). -/
def pointRes : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L) →+
    H1 (AbsoluteGaloisGroup M) (A.PointCoeff M) :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (A.pointCoeffBaseChange τ)
    continuous_of_discreteTopology (pointCoeffBaseChange_smul τ)

variable (A) in
/-- `A.pointRes τ` is the pullback along `(absoluteGaloisGroupMap τ, A.pointCoeffBaseChange τ)`. -/
theorem pointRes_eq_explicitMap1 :
    A.pointRes τ = explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (A.pointCoeffBaseChange τ)
      continuous_of_discreteTopology (pointCoeffBaseChange_smul τ) :=
  (rfl)

/-- **Restriction `H¹(G_L, A(Lˢ)[φ]) → H¹(G_M, A(Mˢ)[φ])`** along an embedding `τ : Lˢ →ₐ[L] Mˢ`
of separable closures. It does not depend on `τ` (`AbelianVariety.kerRes_eq_kerRes`). -/
def kerRes (φ : A ⟶ B) : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ) →+
    H1 (AbsoluteGaloisGroup M) (KerCoeff M φ) :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (kerCoeffBaseChange φ τ)
    continuous_of_discreteTopology (kerCoeffBaseChange_smul τ)

/-- `kerRes τ φ` is the pullback along `(absoluteGaloisGroupMap τ, kerCoeffBaseChange φ τ)`. -/
theorem kerRes_eq_explicitMap1 (φ : A ⟶ B) :
    kerRes τ φ = explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (kerCoeffBaseChange φ τ)
      continuous_of_discreteTopology (kerCoeffBaseChange_smul τ) :=
  (rfl)

/-! ### Independence of the embedding -/

/-- **Restriction on `H¹(G_L, A(Lˢ))` does not depend on the embedding of separable closures.** -/
theorem pointRes_eq_pointRes (τ' : SeparableClosure L →ₐ[L] SeparableClosure M) :
    A.pointRes τ = A.pointRes τ' :=
  explicitMap1_absoluteGaloisGroupMap_eq A.pointCoeffBaseChange pointCoeffBaseChange_smul
    pointCoeffBaseChange_comp τ τ'

/-- **Restriction on `H¹(G_L, A(Lˢ)[φ])` does not depend on the embedding of separable
closures.** -/
theorem kerRes_eq_kerRes (φ : A ⟶ B) (τ' : SeparableClosure L →ₐ[L] SeparableClosure M) :
    kerRes τ φ = kerRes τ' φ :=
  explicitMap1_absoluteGaloisGroupMap_eq (kerCoeffBaseChange φ) kerCoeffBaseChange_smul
    (fun τ σ P ↦ Subtype.ext <| by
      rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange, DistribMulActionHom.coe_smul_ker,
        pointCoeffBaseChange_comp]) τ τ'

/-! ### Functoriality -/

/-- **Restriction is transitive** in a tower `K → L → M → N`, for any embeddings of the separable
closures. -/
theorem pointRes_pointRes {N : Type u} [Field N] [Algebra K N] [Algebra M N] [IsScalarTower K M N]
    [Algebra L N] [IsScalarTower K L N] [IsScalarTower L M N]
    (τ' : SeparableClosure M →ₐ[M] SeparableClosure N)
    (τ'' : SeparableClosure L →ₐ[L] SeparableClosure N)
    (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :
    A.pointRes τ' (A.pointRes τ x) = A.pointRes τ'' x := by
  rw [pointRes_eq_pointRes τ'' (compSeparableClosure τ τ')]
  refine DFunLike.congr_fun ((explicitMap1_comp ..).symm.trans
    (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_)) x
  · exact ContinuousMonoidHom.ext fun g ↦
      (absoluteGaloisGroupMap_compSeparableClosure τ τ' g).symm
  · exact AddMonoidHom.ext fun P ↦ pointCoeffBaseChange_pointCoeffBaseChange τ τ' _
      (compSeparableClosure_apply τ τ') P

/-- **Restriction is transitive** in a tower `K → L → M → N` on the cohomology of the kernel of a
homomorphism, for any embeddings of the separable closures. -/
theorem kerRes_kerRes {N : Type u} [Field N] [Algebra K N] [Algebra M N] [IsScalarTower K M N]
    [Algebra L N] [IsScalarTower K L N] [IsScalarTower L M N] (φ : A ⟶ B)
    (τ' : SeparableClosure M →ₐ[M] SeparableClosure N)
    (τ'' : SeparableClosure L →ₐ[L] SeparableClosure N)
    (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :
    kerRes τ' φ (kerRes τ φ x) = kerRes τ'' φ x := by
  rw [kerRes_eq_kerRes τ'' φ (compSeparableClosure τ τ')]
  refine DFunLike.congr_fun ((explicitMap1_comp ..).symm.trans
    (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_)) x
  · exact ContinuousMonoidHom.ext fun g ↦
      (absoluteGaloisGroupMap_compSeparableClosure τ τ' g).symm
  · refine AddMonoidHom.ext fun P ↦ Subtype.ext ?_
    rw [AddMonoidHom.comp_apply, coe_kerCoeffBaseChange, coe_kerCoeffBaseChange,
      coe_kerCoeffBaseChange]
    exact pointCoeffBaseChange_pointCoeffBaseChange τ τ' _ (compSeparableClosure_apply τ τ') _

/-- **Restriction commutes with the map induced by a homomorphism** `φ : A ⟶ B` on
`H¹(G, A) → H¹(G, B)`. -/
@[simp]
theorem pointRes_explicitCoeff1_pointCoeffMap (φ : A ⟶ B)
    (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :
    B.pointRes τ (explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology x) =
      explicitCoeff1 _ _ (pointCoeffMap M φ) continuous_of_discreteTopology (A.pointRes τ x) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (AddMonoidHom.ext fun P ↦ pointCoeffBaseChange_pointCoeffMap τ φ P) x

/-- **Restriction commutes with `H¹(G, A[φ]) → H¹(G, A)`**, the map induced by the inclusion of the
kernel of `φ`. -/
@[simp]
theorem pointRes_explicitCoeff1_kerSubtype (φ : A ⟶ B)
    (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :
    A.pointRes τ
        (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology x) =
      explicitCoeff1 _ _ (pointCoeffMap M φ).kerSubtype continuous_of_discreteTopology
        (kerRes τ φ x) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  refine explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (AddMonoidHom.ext fun P ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass,
    DistribMulActionHom.kerSubtype_apply, coe_kerCoeffBaseChange]

/-- Restriction commutes with the maps on the cohomology of kernels induced by a commutative
square. -/
@[simp]
theorem kerRes_explicitCoeff1_kerCoeffMap {φ : A ⟶ B} {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B')
    (h : φ ≫ β = α ≫ φ') (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :
    kerRes τ φ' (explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology x) =
      explicitCoeff1 _ _ (kerCoeffMap M α β h) continuous_of_discreteTopology (kerRes τ φ x) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  refine explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (AddMonoidHom.ext fun P ↦ Subtype.ext ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, coe_kerCoeffBaseChange,
    coe_kerCoeffMap, pointCoeffBaseChange_pointCoeffMap]

/-- **A class that vanishes over `M` vanishes over every extension of `M`**: if `M` embeds into `N`
over `L` and the restriction of `x` to `M` is zero, then so is its restriction to `N`, for any
embeddings of the separable closures. -/
theorem pointRes_eq_zero_of_algHom {N : Type u} [Field N] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] (j : M →ₐ[L] N) (τ' : SeparableClosure L →ₐ[L] SeparableClosure N)
    {x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)} (hx : A.pointRes τ x = 0) :
    A.pointRes τ' x = 0 := by
  let : Algebra M N := j.toRingHom.toAlgebra
  have : IsScalarTower L M N := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  have : IsScalarTower K M N := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K L N, IsScalarTower.algebraMap_apply K L M,
      ← IsScalarTower.algebraMap_apply L M N]
  rw [← pointRes_pointRes τ (IsSepClosed.lift : SeparableClosure M →ₐ[M] SeparableClosure N) τ',
    hx, map_zero]

end TauCeti.AlgebraicGeometry.AbelianVariety
