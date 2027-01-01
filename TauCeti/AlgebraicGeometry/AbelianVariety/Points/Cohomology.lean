/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import TauCeti.FieldTheory.GaloisCohomology.RestrictedCoefficients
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

A commutative square `φ ≫ β = α ≫ φ'` of homomorphisms induces a map `A(Lˢ)[φ] → A'(Lˢ)[φ']`
(`AbelianVariety.kerCoeffMap`), with which restriction commutes as well.

## Main definitions

* `AbelianVariety.pointRes`: restriction `H¹(G_L, A(Lˢ)) → H¹(G_M, A(Mˢ))`.
* `AbelianVariety.kerRes`: restriction `H¹(G_L, A(Lˢ)[φ]) → H¹(G_M, A(Mˢ)[φ])`.
* `AbelianVariety.resPointRepH1Map`: the map `H¹(M, A(Kˢ)) → H¹(M, A(Mˢ))` for an extension `M` of
  `K`, where the Galois group of `M` acts on `A(Kˢ)` through that of `K`.

## Main results

* `AbelianVariety.pointRes_eq_pointRes` and `AbelianVariety.kerRes_eq_kerRes`: restriction does not
  depend on the embedding of separable closures.
* `AbelianVariety.pointRes_pointRes` and `AbelianVariety.kerRes_kerRes`: restriction is transitive
  in a tower of fields.
* `AbelianVariety.pointRes_explicitCoeff1_pointCoeffMap` and
  `AbelianVariety.pointRes_explicitCoeff1_kerSubtype`: restriction commutes with the maps induced
  by a homomorphism and by the inclusion of its kernel.
* `AbelianVariety.resPointRepH1Map_resMap` and `AbelianVariety.resPointRepH1Map_pointRepMap`: the
  change of coefficients `resPointRepH1Map` carries restriction with coefficients `A(Kˢ)` to
  `pointRes`, and is natural in `A`.
* `AbelianVariety.pointRes_eq_zero_of_resMap_eq_zero`: a class that is trivial in
  `H¹(M, A(Kˢ))` is trivial in `H¹(M, A(Mˢ))`.
* `AbelianVariety.explicitCoeff1_pointCoeffMap_mul`: the map induced on `H¹(G_L, A(Lˢ))` by a
  homomorphism is additive for the pointwise group law on homomorphisms.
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
open scoped Hom

universe u

variable {K : Type u} [Field K] {A B A' B' : AbelianVariety K}
  {L : Type u} [Field L] [Algebra K L] {M : Type u} [Field M] [Algebra K M]

/-! ### The group law on homomorphisms, and torsion -/

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps on
`H¹(G_L, A(Lˢ))`. -/
@[simp]
theorem explicitCoeff1_pointCoeffMap_mul (φ ψ : A ⟶ B) :
    explicitCoeff1 _ _ (pointCoeffMap L (φ * ψ)) continuous_of_discreteTopology =
      explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology +
        explicitCoeff1 _ _ (pointCoeffMap L ψ) continuous_of_discreteTopology :=
  explicitCoeff1_eq_add _ _ _ _ _ _ _ _ (pointCoeffMap_mul φ ψ)

/-- The trivial homomorphism induces the zero map on `H¹(G_L, A(Lˢ))`. -/
theorem explicitCoeff1_pointCoeffMap_one :
    explicitCoeff1 _ _ (pointCoeffMap L (1 : A ⟶ B)) continuous_of_discreteTopology = 0 :=
  explicitCoeff1_eq_zero _ _ _ _ fun P ↦ by
    rw [pointCoeffMap_one, DistribMulActionHom.zero_apply]

/-- An integer power of a homomorphism, for the pointwise group law, induces the corresponding
multiple of its map on `H¹(G_L, A(Lˢ))`. -/
@[simp]
theorem explicitCoeff1_pointCoeffMap_zpow (φ : A ⟶ B) (n : ℤ) :
    explicitCoeff1 _ _ (pointCoeffMap L (φ ^ n)) continuous_of_discreteTopology =
      n • explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology := by
  simpa only [AddMonoidHom.mk'_apply, toMul_zsmul, toMul_ofMul] using
    map_zsmul (AddMonoidHom.mk' (fun g : Additive (A ⟶ B) ↦
      explicitCoeff1 _ _ (pointCoeffMap L g.toMul) continuous_of_discreteTopology)
        fun g h ↦ explicitCoeff1_pointCoeffMap_mul g.toMul h.toMul) n (Additive.ofMul φ)

/-- **The endomorphism `[n]` acts on `H¹(G_L, A(Lˢ))` as multiplication by `n`.** -/
@[simp]
theorem explicitCoeff1_pointCoeffMap_mulBy (n : ℤ)
    (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :
    explicitCoeff1 _ _ (pointCoeffMap L (mulBy A n)) continuous_of_discreteTopology x = n • x := by
  simp only [mulBy_eq_zpow, explicitCoeff1_pointCoeffMap_zpow, pointCoeffMap_id]
  rw [smul_apply, explicitCoeff1_id, AddMonoidHom.id_apply]

variable (A L) in
/-- **`H¹(G_L, A(Lˢ))` is a torsion group**: a class is split by a finite extension of `L`, whose
degree kills it. -/
theorem isAddTorsion_H1_pointCoeff :
    IsAddTorsion (H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) := fun x ↦ by
  rw [← (galRepOfModuleH1Equiv ℤ L (A.PointCoeff L)).injective.isOfFinAddOrder_iff
    (f := (galRepOfModuleH1Equiv ℤ L (A.PointCoeff L)).toAddMonoidHom)]
  exact ContinuousCohomology.isAddTorsion_continuousCohomology _ _

/-! ### Commutative squares and the cohomology of kernels -/

section Kernels

variable {φ : A ⟶ B} {φ' : A' ⟶ B'}

/-- The map on the cohomology of kernels induced by a commutative square is compatible with
`H¹(G, A[φ]) → H¹(G, A)`. -/
@[simp]
theorem explicitCoeff1_kerSubtype_kerCoeffMap (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ')
    (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :
    explicitCoeff1 _ _ (pointCoeffMap L φ').kerSubtype continuous_of_discreteTopology
        (explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology x) =
      explicitCoeff1 _ _ (pointCoeffMap L α) continuous_of_discreteTopology
        (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology x) := by
  let ι := (pointCoeffMap L φ).kerSubtype
  rw [explicitCoeff1_explicitCoeff1 _ _ _ _ ((pointCoeffMap L α).comp ι) _ _
      continuous_of_discreteTopology fun P ↦ ?_,
    explicitCoeff1_explicitCoeff1 _ _ ι _ ((pointCoeffMap L α).comp ι) _ _
      continuous_of_discreteTopology fun _ ↦ rfl]
  simp only [ι, DistribMulActionHom.comp_apply, DistribMulActionHom.kerSubtype_apply,
    coe_kerCoeffMap]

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
    (kerCoeffBaseChange_comp φ) τ τ'

/-! ### Functoriality -/

/-- **Restriction is transitive** in a tower `K → L → M → N`, for any embeddings of the separable
closures. -/
theorem pointRes_pointRes {N : Type u} [Field N] [Algebra K N] [Algebra M N] [IsScalarTower K M N]
    [Algebra L N] [IsScalarTower K L N] [IsScalarTower L M N]
    (τ' : SeparableClosure M →ₐ[M] SeparableClosure N)
    (τ'' : SeparableClosure L →ₐ[L] SeparableClosure N)
    (x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)) :
    A.pointRes τ' (A.pointRes τ x) = A.pointRes τ'' x :=
  explicitMap1_explicitMap1_absoluteGaloisGroupMap τ (pointCoeffBaseChange_smul τ) τ'
    (pointCoeffBaseChange_smul τ') A.pointCoeffBaseChange pointCoeffBaseChange_smul
    pointCoeffBaseChange_comp
    (fun P ↦ (pointCoeffBaseChange_pointCoeffBaseChange τ τ' _
      (compSeparableClosure_apply τ τ') P).symm) τ'' x

/-- **Restriction is transitive** in a tower `K → L → M → N` on the cohomology of the kernel of a
homomorphism, for any embeddings of the separable closures. -/
theorem kerRes_kerRes {N : Type u} [Field N] [Algebra K N] [Algebra M N] [IsScalarTower K M N]
    [Algebra L N] [IsScalarTower K L N] [IsScalarTower L M N] (φ : A ⟶ B)
    (τ' : SeparableClosure M →ₐ[M] SeparableClosure N)
    (τ'' : SeparableClosure L →ₐ[L] SeparableClosure N)
    (x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :
    kerRes τ' φ (kerRes τ φ x) = kerRes τ'' φ x :=
  explicitMap1_explicitMap1_absoluteGaloisGroupMap τ (kerCoeffBaseChange_smul τ) τ'
    (kerCoeffBaseChange_smul τ') (kerCoeffBaseChange φ) kerCoeffBaseChange_smul
    (kerCoeffBaseChange_comp φ)
    (fun P ↦ Subtype.ext <| by
      rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange, coe_kerCoeffBaseChange]
      exact (pointCoeffBaseChange_pointCoeffBaseChange τ τ' _
        (compSeparableClosure_apply τ τ') _).symm) τ'' x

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

/-! ### The coefficients `A(Kˢ)` over an extension -/

variable (A M) in
/-- **The change of coefficients `H¹(M, A(Kˢ)) → H¹(M, A(Mˢ))`** for an extension `M` of `K`. On the
left the absolute Galois group of `M` acts on `A(Kˢ)` through Mathlib's map
`Field.absoluteGaloisGroup.map` to that of `K`. The map is induced by the inclusion
`A(Kˢ) → A(Mˢ)` along an embedding of separable closures that corresponds to it. -/
def resPointRepH1Map :
    continuousCohomology 1 (A.pointRep.res (Field.absoluteGaloisGroup.map (algebraMap K M) :
      Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K)) →+
        H1 (AbsoluteGaloisGroup M) (A.PointCoeff M) :=
  resH1CoeffMap ℤ (exists_absoluteGaloisGroupMap_eq_map K M).choose_spec
    (A.pointCoeffBaseChange (exists_absoluteGaloisGroupMap_eq_map K M).choose)
    (pointCoeffBaseChange_smul _)

/-- The map `resPointRepH1Map` is a change of coefficients `TauCeti.resH1CoeffMap` along the
inclusion `A(Kˢ) → A(Mˢ)` of some embedding of separable closures. -/
theorem exists_resPointRepH1Map_eq :
    ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure M)
      (h : ∀ g, absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map
        (algebraMap K M) g) = absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv M g)),
      ∀ A : AbelianVariety K, A.resPointRepH1Map M =
        resH1CoeffMap ℤ h (A.pointCoeffBaseChange τ) (pointCoeffBaseChange_smul τ) :=
  ⟨_, _, fun _ ↦ rfl⟩

/-- **Restriction with coefficients `A(Kˢ)`, followed by the change of coefficients to `A(Mˢ)`, is
`A.pointRes τ`**, for every embedding `τ` of separable closures. -/
theorem resPointRepH1Map_resMap (τ : SeparableClosure K →ₐ[K] SeparableClosure M)
    (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :
    A.resPointRepH1Map M
        ((ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K M))
          (𝟙 (A.pointRep.res _)) 1).hom (A.pointRepH1Equiv x)) = A.pointRes τ x := by
  obtain ⟨τ', h, hτ'⟩ := exists_resPointRepH1Map_eq (K := K) (M := M)
  rw [hτ', pointRes_eq_pointRes τ τ', pointRes_eq_explicitMap1, pointRepH1Equiv_def]
  exact resH1CoeffMap_resMap ℤ h _ _ x

/-- **The change of coefficients `H¹(M, A(Kˢ)) → H¹(M, A(Mˢ))` is natural in the abelian
variety.** -/
theorem resPointRepH1Map_pointRepMap (φ : A ⟶ B)
    (y : continuousCohomology 1 (A.pointRep.res (Field.absoluteGaloisGroup.map (algebraMap K M) :
      Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K))) :
    B.resPointRepH1Map M (((continuousCohomologyFunctor _ _ 1).map (TopRep.resMap
        (Field.absoluteGaloisGroup.map (algebraMap K M) :
          Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K) (pointRepMap φ))).hom y) =
      explicitCoeff1 _ _ (pointCoeffMap M φ) continuous_of_discreteTopology
        (A.resPointRepH1Map M y) := by
  obtain ⟨τ, h, hτ⟩ := exists_resPointRepH1Map_eq (K := K) (M := M)
  have hφ (P : A.PointCoeff K) := pointRepMap_hom_pointRepEquiv φ P
  simp only [pointRepEquiv_def] at hφ
  rw [hτ, hτ]
  exact resH1CoeffMap_coeffMap ℤ h _ _ (pointRepMap φ) (pointCoeffMap K φ).toAddMonoidHom
    hφ _ _
    (fun P ↦ (pointCoeffBaseChange_pointCoeffMap τ φ P).symm) y

/-- **A class that is trivial in `H¹(M, A(Kˢ))` is trivial in `H¹(M, A(Mˢ))`.** Let `M` be an
extension of `K`. If the restriction to the absolute Galois group of `M` of a class of `H¹(K, A)`
vanishes with coefficients in `A(Kˢ)`, then its restriction `A.pointRes τ` with coefficients in
`A(Mˢ)` vanishes, for any embedding `τ` of separable closures. -/
theorem pointRes_eq_zero_of_resMap_eq_zero (τ : SeparableClosure K →ₐ[K] SeparableClosure M)
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)}
    (hx : (ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K M))
      (𝟙 (A.pointRep.res _)) 1).hom (A.pointRepH1Equiv x) = 0) : A.pointRes τ x = 0 := by
  rw [← resPointRepH1Map_resMap, hx, map_zero]

end TauCeti.AlgebraicGeometry.AbelianVariety
