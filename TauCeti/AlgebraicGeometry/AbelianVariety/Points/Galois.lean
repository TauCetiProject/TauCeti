/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete
public import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RepresentationTheory.Continuous.TopRep.Zsmul

/-!
# The Galois modules of points of an abelian variety

Let `A` be an abelian variety over a field `K` and `L` an extension field of `K`, with separable
closure `Lˢ` and absolute Galois group `G_L`. The points of `A` over `Lˢ` form a discrete
`G_L`-module `A.PointCoeff L = A(Lˢ)`, the coefficient module of the Galois cohomology
`H¹(L, A)`. For `L = K` this is the module of the global cohomology of `A`. For the completions
`L = K_v` of a number field these are the modules of its classical local cohomology, while
`AbelianVariety.sha` uses `A(Kˢ)` with the action of the Galois group of `K_v`. Taking
points of the fixed variety `A` over all of these fields avoids a base change of `A`; by
`AbelianVariety.PointCoeff.baseChangeEquiv` the points of the base change of `A` to `L` give the
same `G_L`-module.

An `L`-embedding `τ : Lˢ → Mˢ` of separable closures, for a tower `K → L → M`, induces
`A(Lˢ) → A(Mˢ)`, equivariant along the map of Galois groups `G_M → G_L` attached to `τ`. A
homomorphism `φ : A ⟶ B` induces an equivariant map `A(Lˢ) → B(Lˢ)`, whose kernel
`KerCoeff L φ = A(Lˢ)[φ]` is again a discrete `G_L`-module; for `φ = [n]` it is the module of
`n`-torsion points. The points of `A` over `L` are the `G_L`-invariants of `A(Lˢ)`.

## Main definitions

* `AbelianVariety.PointCoeff`: the discrete `G_L`-module `A(Lˢ)`.
* `AbelianVariety.pointCoeffMap`: the equivariant map `A(Lˢ) → B(Lˢ)` of a homomorphism `A ⟶ B`.
* `AbelianVariety.pointCoeffBaseChange`: the map `A(Lˢ) → A(Mˢ)` along an embedding `Lˢ → Mˢ`.
* `AbelianVariety.basePointCoeff`, `AbelianVariety.basePointEquivInvariants`: the inclusion
  `A(L) → A(Lˢ)` and the isomorphism `A(L) ≅ H⁰(G_L, A(Lˢ))`.
* `AbelianVariety.pointRep`, `AbelianVariety.pointRepMap`: the module `A(Kˢ)` as a topological
  representation of `Field.absoluteGaloisGroup K`, and the map of a homomorphism `A ⟶ B`.
* `AbelianVariety.pointRepH1Equiv`: the comparison of its degree-one continuous cohomology with
  cocycle classes for the action of `Gal(Kˢ/K)` on `A(Kˢ)`.
* `AbelianVariety.KerCoeff`: the discrete `G_L`-module `A(Lˢ)[φ]`.
* `AbelianVariety.kerMapHomEquivKerCoeff`: `A(Lˢ)[φ]` is the kernel of `φ` on the points `A(Lˢ)`.
* `AbelianVariety.kerCoeffMap`: the map `A(Lˢ)[φ] → A'(Lˢ)[φ']` of a commutative square.

## Main results

* `AbelianVariety.PointCoeff.instContinuousSMul`: `A(Lˢ)` is a discrete `G_L`-module.
* `AbelianVariety.pointCoeffEquiv_map_mem_range_pointCoeffBaseChange`: a point of `A` over a
  separable extension of `L` comes from `A(Lˢ)`.
* `AbelianVariety.pointCoeffBaseChange_smul`: `A(Lˢ) → A(Mˢ)` is equivariant along `G_M → G_L`.
* `AbelianVariety.ker_pointCoeffMap_mulBy`: the kernel of `[n]` on `A(Lˢ)` is the `n`-torsion.
* `AbelianVariety.pointRepH1Equiv_explicitCoeff1`: `pointRepH1Equiv` is natural in `A`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Over

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology
open scoped Hom

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K) {B C A' B' A'' B'' : AbelianVariety K}
  (L : Type u) [Field L] [Algebra K L] {M N : Type u} [Field M] [Algebra K M]
  [Field N] [Algebra K N]

/-! ### The points over the separable closure -/

/-- **The points `A(Lˢ)`** of an abelian variety `A` over `K` with values in a separable closure
of an extension `L` of `K`, as the coefficient module of the Galois cohomology of `A` over `L`. It
carries the discrete topology and the action of `G_L`. -/
def PointCoeff : Type u := ForcedDiscrete (A.Points (SeparableClosure L))

instance PointCoeff.instAddCommGroup : AddCommGroup (A.PointCoeff L) :=
  inferInstanceAs (AddCommGroup (ForcedDiscrete (A.Points (SeparableClosure L))))

instance PointCoeff.instTopologicalSpace : TopologicalSpace (A.PointCoeff L) :=
  inferInstanceAs (TopologicalSpace (ForcedDiscrete (A.Points (SeparableClosure L))))

instance PointCoeff.instDiscreteTopology : DiscreteTopology (A.PointCoeff L) :=
  inferInstanceAs (DiscreteTopology (ForcedDiscrete (A.Points (SeparableClosure L))))

/-- The identification of `A.PointCoeff L` with the points of `A` over `Lˢ`. -/
def pointCoeffEquiv : A.Points (SeparableClosure L) ≃+ A.PointCoeff L :=
  ForcedDiscrete.addEquiv _

variable {A L}

/-- Two elements of `A(Lˢ)` are equal when the underlying morphisms `Spec Lˢ ⟶ A` are. -/
@[ext]
theorem PointCoeff.ext {P Q : A.PointCoeff L}
    (h : ((A.pointCoeffEquiv L).symm P).toMul.left = ((A.pointCoeffEquiv L).symm Q).toMul.left) :
    P = Q :=
  (A.pointCoeffEquiv L).symm.injective (Points.ext h)

/-! ### The Galois action -/

/-- `G_L` acts on `A(Lˢ)` through its action on `Lˢ`. -/
instance PointCoeff.instSMul : SMul (AbsoluteGaloisGroup L) (A.PointCoeff L) where
  smul σ P := A.pointCoeffEquiv L
    (Points.map (σ.toAlgHom.restrictScalars K) ((A.pointCoeffEquiv L).symm P))

/-- The Galois action on `A(Lˢ)` is extension of scalars along the automorphism. -/
@[simp]
theorem pointCoeffEquiv_symm_smul (σ : AbsoluteGaloisGroup L) (P : A.PointCoeff L) :
    (A.pointCoeffEquiv L).symm (σ • P) =
      Points.map (σ.toAlgHom.restrictScalars K) ((A.pointCoeffEquiv L).symm P) :=
  (rfl)

/-- The Galois action on a point of `A` over `Lˢ`, read in `A.PointCoeff L`. -/
@[simp]
theorem smul_pointCoeffEquiv (σ : AbsoluteGaloisGroup L) (P : A.Points (SeparableClosure L)) :
    σ • A.pointCoeffEquiv L P = A.pointCoeffEquiv L (Points.map (σ.toAlgHom.restrictScalars K) P) :=
  (rfl)

/-- For `L = K`, the action on `A(Kˢ)` is the Galois action `CategoryTheory.Over.pointGaloisAction`
on the points of the scheme `A` over `K`. -/
theorem toMul_pointCoeffEquiv_symm_smul (σ : AbsoluteGaloisGroup K) (P : A.PointCoeff K) :
    ((A.pointCoeffEquiv K).symm (σ • P)).toMul =
      σ • ((A.pointCoeffEquiv K).symm P).toMul := by
  rw [pointCoeffEquiv_symm_smul, ← Points.toMul_map_algEquiv]
  exact congrArg _ (Points.map_congr (fun _ ↦ rfl) _)

instance PointCoeff.instDistribMulAction :
    DistribMulAction (AbsoluteGaloisGroup L) (A.PointCoeff L) where
  one_smul P := by
    obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv L).surjective P
    have h : Points.map (AlgHom.restrictScalars K (1 : AbsoluteGaloisGroup L).toAlgHom) P =
        Points.map (AlgHom.id K _) P := Points.map_congr (fun _ ↦ rfl) P
    rw [smul_pointCoeffEquiv, h, Points.map_id, AddMonoidHom.id_apply]
  mul_smul σ τ P := by
    obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv L).surjective P
    rw [smul_pointCoeffEquiv, smul_pointCoeffEquiv, smul_pointCoeffEquiv, Points.map_map]
    exact congrArg _ (Points.map_congr (fun _ ↦ rfl) P)
  smul_zero σ := by
    rw [← map_zero (A.pointCoeffEquiv L), smul_pointCoeffEquiv, map_zero]
  smul_add σ P Q := by
    obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv L).surjective P
    obtain ⟨Q, rfl⟩ := (A.pointCoeffEquiv L).surjective Q
    simp only [← map_add, smul_pointCoeffEquiv]

/-- An element of `G_L` stabilizes a point of `A(Lˢ)`, read in `A.PointCoeff L`, if and only if it
fixes the point. -/
theorem mem_stabilizer_pointCoeffEquiv_iff {σ : AbsoluteGaloisGroup L}
    {P : A.Points (SeparableClosure L)} :
    σ ∈ MulAction.stabilizer (AbsoluteGaloisGroup L) (A.pointCoeffEquiv L P) ↔
      Points.map (σ.toAlgHom.restrictScalars K) P = P := by
  rw [MulAction.mem_stabilizer_iff, smul_pointCoeffEquiv, EmbeddingLike.apply_eq_iff_eq]

/-- **`A(Lˢ)` is a discrete `G_L`-module**: a point has finitely many coordinates in `Lˢ`, and the
automorphisms fixing them form an open subgroup, which fixes the point. -/
instance PointCoeff.instContinuousSMul :
    ContinuousSMul (AbsoluteGaloisGroup L) (A.PointCoeff L) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun P ↦ ?_
  obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv L).surjective P
  obtain ⟨s, hs⟩ := Over.exists_finset_specOverMap_comp_eq A.toOver P.toMul
  refine Subgroup.isOpen_mono (H₁ := ⨅ a ∈ s, MulAction.stabilizer (AbsoluteGaloisGroup L) a)
    (fun σ hσ ↦ ?_) ?_
  · simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hσ
    rw [MulAction.mem_stabilizer_iff, smul_pointCoeffEquiv]
    have h : Points.map (σ.toAlgHom.restrictScalars K) P = Points.map (AlgHom.id K _) P := by
      apply Additive.toMul.injective
      rw [Points.toMul_map, Points.toMul_map]
      refine hs _ _ fun a ha ↦ ?_
      rw [AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply, AlgHom.id_apply,
        ← AlgEquiv.smul_def, hσ a ha]
    rw [h, Points.map_id, AddMonoidHom.id_apply]
  · simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun a _ ↦ stabilizer_isOpen_of_isIntegral a

/-! ### Homomorphisms of abelian varieties -/

variable (L) in
/-- **The map `A(Lˢ) → B(Lˢ)`** of a homomorphism `φ : A ⟶ B` of abelian varieties over `K`, as a
`G_L`-equivariant homomorphism. -/
def pointCoeffMap (φ : A ⟶ B) : A.PointCoeff L →+[AbsoluteGaloisGroup L] B.PointCoeff L where
  toAddMonoidHom := (B.pointCoeffEquiv L).toAddMonoidHom.comp
    ((Points.mapHom _ φ).comp (A.pointCoeffEquiv L).symm.toAddMonoidHom)
  map_smul' _ _ := congrArg (B.pointCoeffEquiv L) (Points.map_mapHom _ φ _).symm

/-- `pointCoeffMap L φ` is the map induced by `φ` on points over `Lˢ`. -/
@[simp]
theorem pointCoeffEquiv_symm_pointCoeffMap (φ : A ⟶ B) (P : A.PointCoeff L) :
    (B.pointCoeffEquiv L).symm (pointCoeffMap L φ P) =
      Points.mapHom _ φ ((A.pointCoeffEquiv L).symm P) :=
  (rfl)

/-- The map induced by `φ` on a point of `A` over `Lˢ`, read in `A.PointCoeff L`. -/
@[simp]
theorem pointCoeffMap_pointCoeffEquiv (φ : A ⟶ B) (P : A.Points (SeparableClosure L)) :
    pointCoeffMap L φ (A.pointCoeffEquiv L P) = B.pointCoeffEquiv L (Points.mapHom _ φ P) :=
  (rfl)

@[simp]
theorem pointCoeffMap_id : pointCoeffMap L (𝟙 A) = .id _ :=
  DistribMulActionHom.ext fun P ↦ (A.pointCoeffEquiv L).symm.injective <| by
    rw [pointCoeffEquiv_symm_pointCoeffMap, Points.mapHom_id, AddMonoidHom.id_apply,
      DistribMulActionHom.id_apply]

/-- The map on points over `Lˢ` is functorial in the abelian variety. -/
theorem pointCoeffMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    pointCoeffMap L (φ ≫ ψ) = (pointCoeffMap L ψ).comp (pointCoeffMap L φ) :=
  DistribMulActionHom.ext fun P ↦ (C.pointCoeffEquiv L).symm.injective <| by
    rw [DistribMulActionHom.comp_apply, pointCoeffEquiv_symm_pointCoeffMap, Points.mapHom_comp,
      pointCoeffEquiv_symm_pointCoeffMap, pointCoeffEquiv_symm_pointCoeffMap,
      AddMonoidHom.comp_apply]

/-- A commutative square of homomorphisms of abelian varieties induces a commutative square of maps
on points over `Lˢ`. -/
theorem pointCoeffMap_comm {φ : A ⟶ B} {φ' : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}
    (h : φ ≫ β = α ≫ φ') (P : A.PointCoeff L) :
    pointCoeffMap L β (pointCoeffMap L φ P) = pointCoeffMap L φ' (pointCoeffMap L α P) := by
  rw [← DistribMulActionHom.comp_apply, ← pointCoeffMap_comp, h, pointCoeffMap_comp,
    DistribMulActionHom.comp_apply]

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps on
points over `Lˢ`. -/
@[simp]
theorem pointCoeffMap_mul (φ ψ : A ⟶ B) (P : A.PointCoeff L) :
    pointCoeffMap L (φ * ψ) P = pointCoeffMap L φ P + pointCoeffMap L ψ P :=
  (B.pointCoeffEquiv L).symm.injective <| by
    simp only [map_add, pointCoeffEquiv_symm_pointCoeffMap, Points.mapHom_mul, add_apply]

/-- The trivial homomorphism induces the zero map on points over `Lˢ`. -/
@[simp]
theorem pointCoeffMap_one : pointCoeffMap L (1 : A ⟶ B) = 0 :=
  DistribMulActionHom.ext fun P ↦ (B.pointCoeffEquiv L).symm.injective <| by
    rw [pointCoeffEquiv_symm_pointCoeffMap, Points.mapHom_one, zero_apply,
      DistribMulActionHom.zero_apply, map_zero]

/-- The endomorphism `[n]` multiplies the points over `Lˢ` by `n`. -/
@[simp]
theorem pointCoeffMap_mulBy (n : ℤ) (P : A.PointCoeff L) :
    pointCoeffMap L (mulBy A n) P = n • P :=
  (A.pointCoeffEquiv L).symm.injective <| by
    rw [pointCoeffEquiv_symm_pointCoeffMap, Points.mapHom_mulBy, map_zsmul]

/-- The trivial abelian variety has only one point over `Lˢ`. -/
instance PointCoeff.uniqueTrivial : Unique ((trivial K).PointCoeff L) :=
  ((trivial K).pointCoeffEquiv L).symm.toEquiv.unique

/-! ### Rational points -/

variable (A L) in
/-- **The inclusion `A(L) → A(Lˢ)`**. -/
def basePointCoeff : A.Points L →+ A.PointCoeff L :=
  (A.pointCoeffEquiv L).toAddMonoidHom.comp
    (Points.map (IsScalarTower.toAlgHom K L (SeparableClosure L)))

/-- The inclusion `A(L) → A(Lˢ)` is extension of scalars along `L → Lˢ`. -/
theorem basePointCoeff_apply (P : A.Points L) :
    A.basePointCoeff L P =
      A.pointCoeffEquiv L (Points.map (IsScalarTower.toAlgHom K L (SeparableClosure L)) P) :=
  (rfl)

theorem basePointCoeff_injective : Function.Injective (A.basePointCoeff L) :=
  (A.pointCoeffEquiv L).injective.comp (Points.map_injective _ (algebraMap L _).injective)

/-- **A point of `A(Lˢ)` is fixed by `G_L` exactly when it comes from `A(L)`.** -/
theorem mem_H0_pointCoeff_iff {P : A.PointCoeff L} :
    P ∈ H0 (AbsoluteGaloisGroup L) (A.PointCoeff L) ↔ P ∈ (A.basePointCoeff L).range := by
  obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv L).surjective P
  have h := Points.mem_range_map_iff (P := P) (IsScalarTower.toAlgHom K L (SeparableClosure L))
    (Set.range fun σ : AbsoluteGaloisGroup L ↦ σ.toAlgHom.restrictScalars K) <| by
      ext a
      simpa using InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) a
  simp only [Set.forall_mem_range, AddMonoidHom.mem_range] at h
  simp only [FixedPoints.mem_addSubgroup, smul_pointCoeffEquiv, AddMonoidHom.mem_range,
    basePointCoeff_apply, (A.pointCoeffEquiv L).injective.eq_iff, h]

/-- The Galois group `G_L` fixes the points of `A` over `L`. -/
@[simp]
theorem smul_basePointCoeff (σ : AbsoluteGaloisGroup L) (P : A.Points L) :
    σ • A.basePointCoeff L P = A.basePointCoeff L P :=
  (FixedPoints.mem_addSubgroup _ _ _).1 (mem_H0_pointCoeff_iff.2 ⟨P, rfl⟩) σ

variable (A L) in
/-- **The points of `A` over `L` are the Galois invariants of the points over `Lˢ`.** -/
def basePointEquivInvariants :
    A.Points L ≃+ H0 (AbsoluteGaloisGroup L) (A.PointCoeff L) :=
  (AddMonoidHom.ofInjective basePointCoeff_injective).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.ext fun _ ↦ mem_H0_pointCoeff_iff.symm))

@[simp]
theorem coe_basePointEquivInvariants (P : A.Points L) :
    (A.basePointEquivInvariants L P : A.PointCoeff L) = A.basePointCoeff L P :=
  (rfl)

/-- The action of a homomorphism on `A(Lˢ)` extends its action on `A(L)`. -/
@[simp]
theorem pointCoeffMap_basePointCoeff (φ : A ⟶ B) (P : A.Points L) :
    pointCoeffMap L φ (A.basePointCoeff L P) = B.basePointCoeff L (Points.mapHom L φ P) := by
  rw [basePointCoeff_apply, basePointCoeff_apply, pointCoeffMap_pointCoeffEquiv,
    Points.map_mapHom]

/-- The isomorphism `A(L) ≅ H⁰(G_L, A(Lˢ))` is natural in the abelian variety. -/
theorem pointCoeffMap_coe_basePointEquivInvariants (φ : A ⟶ B) (P : A.Points L) :
    pointCoeffMap L φ (A.basePointEquivInvariants L P : A.PointCoeff L) =
      B.basePointEquivInvariants L (Points.mapHom L φ P) := by
  rw [coe_basePointEquivInvariants, coe_basePointEquivInvariants, pointCoeffMap_basePointCoeff]

/-! ### Change of field -/

section Tower

variable [Algebra L M] [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M)

variable (A) in
/-- **The map `A(Lˢ) → A(Mˢ)`** along an embedding `τ : Lˢ →ₐ[L] Mˢ` of separable closures, for a
tower `K → L → M`. -/
def pointCoeffBaseChange : A.PointCoeff L →+ A.PointCoeff M :=
  (A.pointCoeffEquiv M).toAddMonoidHom.comp
    ((Points.map (τ.restrictScalars K)).comp (A.pointCoeffEquiv L).symm.toAddMonoidHom)

/-- `pointCoeffBaseChange τ` is extension of scalars along `τ`, regarded as a homomorphism over
`K`. -/
@[simp]
theorem pointCoeffBaseChange_pointCoeffEquiv (P : A.Points (SeparableClosure L)) :
    A.pointCoeffBaseChange τ (A.pointCoeffEquiv L P) =
      A.pointCoeffEquiv M (Points.map (τ.restrictScalars K) P) :=
  (rfl)

/-- On underlying morphisms of schemes, `pointCoeffBaseChange τ` is precomposition with
`Spec τ`. -/
@[simp]
theorem pointCoeffEquiv_symm_pointCoeffBaseChange_left (P : A.PointCoeff L) :
    ((A.pointCoeffEquiv M).symm (A.pointCoeffBaseChange τ P)).toMul.left =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ ((A.pointCoeffEquiv L).symm P).toMul.left :=
  Points.toMul_map_left (τ.restrictScalars K) _

/-- **`A(Lˢ) → A(Mˢ)` is injective.** -/
theorem pointCoeffBaseChange_injective : Function.Injective (A.pointCoeffBaseChange τ) :=
  fun P Q hPQ ↦ by
    obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv L).surjective P
    obtain ⟨Q, rfl⟩ := (A.pointCoeffEquiv L).surjective Q
    rw [pointCoeffBaseChange_pointCoeffEquiv, pointCoeffBaseChange_pointCoeffEquiv] at hPQ
    rw [Points.map_injective _ (τ.restrictScalars K).injective
      ((A.pointCoeffEquiv M).injective hPQ)]

/-- **Points over a separable extension come from the separable closure.** Let `F` be a separable
extension of `L`. The image in `A(Mˢ)` of a point of `A` over `F`, along an embedding of `F` in `Mˢ`
over `L`, comes from `Lˢ`. -/
theorem pointCoeffEquiv_map_mem_range_pointCoeffBaseChange {F : Type u} [Field F] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] [Algebra.IsSeparable L F] (j : F →ₐ[L] SeparableClosure M)
    (R : A.Points F) :
    A.pointCoeffEquiv M (Points.map (j.restrictScalars K) R) ∈
      (A.pointCoeffBaseChange τ).range := by
  -- the image of `j` lies in that of `τ`, so `j` factors through `τ`
  have hj (x : F) : j x ∈ Set.range τ :=
    AlgHom.mem_fieldRange.1 <| τ.separableClosure_le_fieldRange <|
      mem_separableClosure_iff.2 <|
        (Algebra.IsSeparable.isSeparable L x).map j j.toRingHom.injective
  obtain ⟨i, hij⟩ := (AlgHom.range_comp_left_of_injective (A := F) τ τ.injective).ge hj
  have hi (x : F) : τ (i x) = j x := DFunLike.congr_fun hij x
  refine ⟨A.pointCoeffEquiv L (Points.map (i.restrictScalars K) R), ?_⟩
  rw [pointCoeffBaseChange_pointCoeffEquiv, Points.map_map]
  exact congrArg _ (Points.map_congr hi R)

/-- **`A(Lˢ) → A(Mˢ)` is equivariant** along the map `G_M → G_L` attached to `τ`. -/
@[simp]
theorem pointCoeffBaseChange_smul (g : AbsoluteGaloisGroup M) (P : A.PointCoeff L) :
    A.pointCoeffBaseChange τ (absoluteGaloisGroupMap τ g • P) = g • A.pointCoeffBaseChange τ P := by
  have h : τ.toRingHom.comp ((absoluteGaloisGroupMap τ g).toAlgHom.restrictScalars K).toRingHom =
      (g.toAlgHom.restrictScalars K).toRingHom.comp τ.toRingHom :=
    RingHom.ext (absoluteGaloisGroupMap_commutes τ g)
  ext1
  simp only [pointCoeffEquiv_symm_pointCoeffBaseChange_left, pointCoeffEquiv_symm_smul,
    Points.toMul_map_left, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, h]

/-- Precomposing the embedding with a Galois automorphism precomposes the map on points with its
action. -/
theorem pointCoeffBaseChange_comp (σ : AbsoluteGaloisGroup L) (P : A.PointCoeff L) :
    A.pointCoeffBaseChange (τ.comp σ.toAlgHom) P = A.pointCoeffBaseChange τ (σ • P) := by
  have h : (τ.comp σ.toAlgHom).toRingHom =
      τ.toRingHom.comp (σ.toAlgHom.restrictScalars K).toRingHom := RingHom.ext fun _ ↦ rfl
  ext1
  simp only [pointCoeffEquiv_symm_pointCoeffBaseChange_left, pointCoeffEquiv_symm_smul,
    Points.toMul_map_left, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, h]

/-- The maps on points compose in a tower `K → L → M → N`. -/
theorem pointCoeffBaseChange_pointCoeffBaseChange [Algebra M N] [IsScalarTower K M N]
    [Algebra L N] [IsScalarTower K L N] (τ' : SeparableClosure M →ₐ[M] SeparableClosure N)
    (τ'' : SeparableClosure L →ₐ[L] SeparableClosure N) (hτ : ∀ x, τ'' x = τ' (τ x))
    (P : A.PointCoeff L) :
    A.pointCoeffBaseChange τ' (A.pointCoeffBaseChange τ P) = A.pointCoeffBaseChange τ'' P := by
  have h : τ'.toRingHom.comp τ.toRingHom = τ''.toRingHom := RingHom.ext fun x ↦ (hτ x).symm
  ext1
  simp only [pointCoeffEquiv_symm_pointCoeffBaseChange_left, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, h]

/-- Change of field commutes with homomorphisms of abelian varieties. -/
theorem pointCoeffBaseChange_pointCoeffMap (φ : A ⟶ B) (P : A.PointCoeff L) :
    B.pointCoeffBaseChange τ (pointCoeffMap L φ P) =
      pointCoeffMap M φ (A.pointCoeffBaseChange τ P) := by
  ext1
  simp only [pointCoeffEquiv_symm_pointCoeffBaseChange_left, pointCoeffEquiv_symm_pointCoeffMap,
    Points.toMul_mapHom, Over.comp_left, Category.assoc]

/-- On points of `A(L)`, `pointCoeffBaseChange τ` is extension of scalars to `M`. -/
@[simp]
theorem pointCoeffBaseChange_basePointCoeff (P : A.Points L) :
    A.pointCoeffBaseChange τ (A.basePointCoeff L P) =
      A.basePointCoeff M (Points.map (IsScalarTower.toAlgHom K L M) P) := by
  rw [basePointCoeff_apply, basePointCoeff_apply,
    pointCoeffBaseChange_pointCoeffEquiv, Points.map_map, Points.map_map]
  refine congrArg _ (Points.map_congr (fun x ↦ ?_) P)
  exact (τ.commutes x).trans (IsScalarTower.algebraMap_apply L M (SeparableClosure M) x)

/-- The isomorphism `A(L) ≅ H⁰(G_L, A(Lˢ))` is natural in the field. -/
theorem pointCoeffBaseChange_coe_basePointEquivInvariants (P : A.Points L) :
    A.pointCoeffBaseChange τ (A.basePointEquivInvariants L P : A.PointCoeff L) =
      A.basePointEquivInvariants M (Points.map (IsScalarTower.toAlgHom K L M) P) := by
  rw [coe_basePointEquivInvariants, coe_basePointEquivInvariants,
    pointCoeffBaseChange_basePointCoeff]

end Tower

/-! ### Comparison with the base change of the abelian variety -/

variable (A L) in
/-- **The Galois module of the base change.** The `G_L`-module of points of the abelian variety
`A.baseChange L` over `L` is that of `A`. -/
def PointCoeff.baseChangeEquiv : (A.baseChange L).PointCoeff L ≃+ A.PointCoeff L :=
  ((A.baseChange L).pointCoeffEquiv L).symm.trans
    ((Points.baseChangeEquiv A L (SeparableClosure L)).trans (A.pointCoeffEquiv L))

/-- The comparison with the base change is the comparison of points over `Lˢ`. -/
@[simp]
theorem PointCoeff.baseChangeEquiv_pointCoeffEquiv
    (P : (A.baseChange L).Points (SeparableClosure L)) :
    PointCoeff.baseChangeEquiv A L ((A.baseChange L).pointCoeffEquiv L P) =
      A.pointCoeffEquiv L (Points.baseChangeEquiv A L _ P) :=
  (rfl)

/-- The comparison with the base change is `G_L`-equivariant. -/
@[simp]
theorem PointCoeff.baseChangeEquiv_smul (σ : AbsoluteGaloisGroup L)
    (P : (A.baseChange L).PointCoeff L) :
    PointCoeff.baseChangeEquiv A L (σ • P) = σ • PointCoeff.baseChangeEquiv A L P := by
  obtain ⟨P, rfl⟩ := ((A.baseChange L).pointCoeffEquiv L).surjective P
  rw [smul_pointCoeffEquiv, baseChangeEquiv_pointCoeffEquiv, baseChangeEquiv_pointCoeffEquiv,
    smul_pointCoeffEquiv, Points.baseChangeEquiv_map]
  exact congrArg _ (Points.map_congr (fun _ ↦ rfl) _)

/-! ### The kernel of a homomorphism -/

variable (L) in
/-- **The kernel `A(Lˢ)[φ]`** of a homomorphism `φ : A ⟶ B` on the points over `Lˢ`, as a
coefficient module of the Galois cohomology of `A` over `L`. For `φ = [n]` it is the module of
`n`-torsion points. Its topology is the subspace topology, which is discrete, and `G_L` acts
continuously by restriction, since `φ` is equivariant
(`DistribMulActionHom.instDistribMulActionKer`). Its inclusion in `A(Lˢ)` is
`(pointCoeffMap L φ).kerSubtype`. -/
abbrev KerCoeff (φ : A ⟶ B) : Type u :=
  (pointCoeffMap L φ : A.PointCoeff L →+ B.PointCoeff L).ker

section Kernel

variable {φ : A ⟶ B}

variable (L φ) in
/-- The Galois module `A(Lˢ)[φ]` is the kernel of `φ` on the group of points `A(Lˢ)`. -/
def kerMapHomEquivKerCoeff : (Points.mapHom (SeparableClosure L) φ).ker ≃+ KerCoeff L φ :=
  (A.pointCoeffEquiv L).kerEquivOfComp (B.pointCoeffEquiv L) (pointCoeffMap_pointCoeffEquiv φ)

@[simp]
theorem coe_kerMapHomEquivKerCoeff_apply (P : (Points.mapHom (SeparableClosure L) φ).ker) :
    (kerMapHomEquivKerCoeff L φ P : A.PointCoeff L) = A.pointCoeffEquiv L P := by
  rw [kerMapHomEquivKerCoeff, AddEquiv.coe_kerEquivOfComp_apply]

@[simp]
theorem coe_kerMapHomEquivKerCoeff_symm_apply (P : KerCoeff L φ) :
    ((kerMapHomEquivKerCoeff L φ).symm P : A.Points (SeparableClosure L)) =
      (A.pointCoeffEquiv L).symm P := by
  rw [kerMapHomEquivKerCoeff, AddEquiv.coe_kerEquivOfComp_symm_apply]

/-- The kernel of `[n]` on `A(Lˢ)` is the `n`-torsion subgroup. -/
theorem ker_pointCoeffMap_mulBy (n : ℤ) :
    (pointCoeffMap L (mulBy A n) : A.PointCoeff L →+ A.PointCoeff L).ker =
      AddSubgroup.torsionBy (A.PointCoeff L) n := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, pointCoeffMap_mulBy]
  exact (Submodule.mem_torsionBy_iff n P).symm

/-- If `φ ≫ ψ = [n]`, the kernel of `φ` on `A(Lˢ)` is killed by `n`. -/
theorem zsmul_coe_kerCoeff_eq_zero {ψ : B ⟶ A} {n : ℤ} (h : φ ≫ ψ = mulBy A n)
    (P : KerCoeff L φ) : n • (P : A.PointCoeff L) = 0 := by
  have hP : pointCoeffMap L φ (P : A.PointCoeff L) = 0 := P.property
  rw [← pointCoeffMap_mulBy, ← h, pointCoeffMap_comp, DistribMulActionHom.comp_apply, hP,
    map_zero]

variable [Algebra L M] [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M)

variable (φ) in
/-- **The map `A(Lˢ)[φ] → A(Mˢ)[φ]`** along an embedding `τ : Lˢ →ₐ[L] Mˢ`, the restriction of
`pointCoeffBaseChange τ`. -/
def kerCoeffBaseChange : KerCoeff L φ →+ KerCoeff M φ :=
  ((A.pointCoeffBaseChange τ).comp (AddSubgroup.subtype _)).codRestrict _ fun P ↦ by
    have hP : pointCoeffMap L φ (P : A.PointCoeff L) = 0 := P.property
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, AddMonoidHom.comp_apply,
      ← pointCoeffBaseChange_pointCoeffMap, AddSubgroup.coe_subtype, hP, map_zero]

@[simp]
theorem coe_kerCoeffBaseChange (P : KerCoeff L φ) :
    (kerCoeffBaseChange φ τ P : A.PointCoeff M) = A.pointCoeffBaseChange τ P :=
  (rfl)

/-- The map `A(Lˢ)[φ] → A(Mˢ)[φ]` is extension of scalars on the kernels of `φ` on points. -/
@[simp]
theorem kerCoeffBaseChange_kerMapHomEquivKerCoeff
    (P : (Points.mapHom (SeparableClosure L) φ).ker) :
    kerCoeffBaseChange φ τ (kerMapHomEquivKerCoeff L φ P) =
      kerMapHomEquivKerCoeff M φ (Points.kerMap (τ.restrictScalars K) φ P) :=
  Subtype.ext <| by simp

/-- `A(Lˢ)[φ] → A(Mˢ)[φ]` is injective. -/
theorem kerCoeffBaseChange_injective : Function.Injective (kerCoeffBaseChange φ τ) :=
  fun P Q hPQ ↦ Subtype.ext <| A.pointCoeffBaseChange_injective τ <| by
    rw [← coe_kerCoeffBaseChange, ← coe_kerCoeffBaseChange, hPQ]

/-- `A(Lˢ)[φ] → A(Mˢ)[φ]` is equivariant along the map `G_M → G_L` attached to `τ`. -/
@[simp]
theorem kerCoeffBaseChange_smul (g : AbsoluteGaloisGroup M) (P : KerCoeff L φ) :
    kerCoeffBaseChange φ τ (absoluteGaloisGroupMap τ g • P) = g • kerCoeffBaseChange φ τ P :=
  Subtype.ext <| by
    rw [coe_kerCoeffBaseChange, DistribMulActionHom.coe_smul_ker,
      DistribMulActionHom.coe_smul_ker, coe_kerCoeffBaseChange, pointCoeffBaseChange_smul]

variable (φ) in
/-- Precomposing the embedding with a Galois automorphism precomposes the map `A(Lˢ)[φ] → A(Mˢ)[φ]`
with its action. -/
theorem kerCoeffBaseChange_comp (σ : AbsoluteGaloisGroup L) (P : KerCoeff L φ) :
    kerCoeffBaseChange φ (τ.comp σ.toAlgHom) P = kerCoeffBaseChange φ τ (σ • P) :=
  Subtype.ext <| by
    rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange, DistribMulActionHom.coe_smul_ker,
      pointCoeffBaseChange_comp]

end Kernel

/-! ### The maps of kernels induced by commutative squares -/

section KernelMap

variable {φ : A ⟶ B} {φ' : A' ⟶ B'} {φ'' : A'' ⟶ B''}

variable (L) in
/-- **The map `A(Lˢ)[φ] → A'(Lˢ)[φ']`** induced by `α : A ⟶ A'`, for a commutative square
`φ ≫ β = α ≫ φ'` of homomorphisms of abelian varieties. -/
def kerCoeffMap (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ') :
    KerCoeff L φ →+[AbsoluteGaloisGroup L] KerCoeff L φ' where
  toAddMonoidHom := ((pointCoeffMap L α : A.PointCoeff L →+ A'.PointCoeff L).comp
    (AddSubgroup.subtype _)).codRestrict _ fun P ↦ by
      have hP : pointCoeffMap L φ (P : A.PointCoeff L) = 0 := P.property
      exact (pointCoeffMap_comm h _).symm.trans ((congrArg _ hP).trans (map_zero _))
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

end KernelMap

/-! ### The points as a topological representation -/

/-- **The discrete Galois module `A(Kˢ)`**, as a topological representation over `ℤ` of the
absolute Galois group of `K`, acting through the restriction of automorphisms to `Kˢ`. -/
@[expose] def pointRep (A : AbelianVariety K) : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) :=
  galRepOfModule ℤ K (A.PointCoeff K)

variable (A) in
/-- The underlying group of `A.pointRep` is `A(Kˢ)`. -/
def pointRepEquiv : A.PointCoeff K ≃+ A.pointRep.V :=
  galRepOfModuleEquiv ℤ K (A.PointCoeff K)

variable (A) in
/-- `A.pointRepEquiv` is the identification `TauCeti.galRepOfModuleEquiv` for the Galois module
`A(Kˢ)`. -/
theorem pointRepEquiv_def : A.pointRepEquiv = galRepOfModuleEquiv ℤ K (A.PointCoeff K) :=
  (rfl)

/-- The Galois action on `A.pointRep` is the action on `A(Kˢ)` of the restriction to `Kˢ`. -/
@[simp]
theorem pointRepEquiv_smul (g : Field.absoluteGaloisGroup K) (P : A.PointCoeff K) :
    A.pointRepEquiv (absoluteGaloisGroupRestrictEquiv K g • P) =
      A.pointRep.ρ g (A.pointRepEquiv P) :=
  galRepOfModuleEquiv_smul ℤ K _ g P

variable (A) in
/-- `A.pointRep` has the discrete topology. -/
instance instDiscreteTopologyPointRep : DiscreteTopology A.pointRep.V :=
  inferInstanceAs (DiscreteTopology (galRepOfModule ℤ K (A.PointCoeff K)).V)

attribute [local instance] TopRep.distribMulAction

variable (A) in
/-- The Galois group acts continuously on `A.pointRep`. -/
instance instContinuousSMulPointRep :
    ContinuousSMul (Field.absoluteGaloisGroup K) A.pointRep.V :=
  inferInstanceAs
    (ContinuousSMul (Field.absoluteGaloisGroup K) (galRepOfModule ℤ K (A.PointCoeff K)).V)

variable (A) in
/-- `H¹(K, A)` as classes of continuous cocycles on `Gal(Kˢ/K)` with values in `A(Kˢ)`. -/
@[expose] def pointRepH1Equiv :
    H1 (AbsoluteGaloisGroup K) (A.PointCoeff K) ≃+ continuousCohomology 1 A.pointRep :=
  galRepOfModuleH1Equiv ℤ K (A.PointCoeff K)

variable (A) in
/-- `A.pointRepH1Equiv` is the comparison `TauCeti.galRepOfModuleH1Equiv` for the Galois module
`A(Kˢ)`. -/
theorem pointRepH1Equiv_def : A.pointRepH1Equiv = galRepOfModuleH1Equiv ℤ K (A.PointCoeff K) :=
  rfl

/-- `pointRepH1Equiv` is pullback of explicit classes along `absoluteGaloisGroupRestrictEquiv K`
and `pointRepEquiv`, followed by the comparison with continuous cohomology. -/
theorem pointRepH1Equiv_apply (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :
    A.pointRepH1Equiv x =
      A.pointRep.explicitH1AddEquivContinuousCohomologyOfDiscrete
        (explicitMap1 (AbsoluteGaloisGroup K) (A.PointCoeff K) (Field.absoluteGaloisGroup K)
          A.pointRep.V (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom
          A.pointRepEquiv.toAddMonoidHom continuous_of_discreteTopology
          (fun g P ↦ (pointRepEquiv_smul g P).trans (TopRep.distribMulAction_smul _ g _).symm)
          x) :=
  galRepOfModuleH1Equiv_apply ℤ K (A.PointCoeff K) x

/-- **The map of representations `A(Kˢ) → B(Kˢ)`** of a homomorphism `φ : A ⟶ B`. -/
def pointRepMap (φ : A ⟶ B) : A.pointRep ⟶ B.pointRep :=
  galRepOfModuleMap (pointCoeffMap K φ).toAddMonoidHom.toIntLinearMap
    fun g P ↦ map_smul (pointCoeffMap K φ) g P

/-- `pointRepMap φ` is the map induced by `φ` on `A(Kˢ)`. -/
@[simp]
theorem pointRepMap_hom_pointRepEquiv (φ : A ⟶ B) (P : A.PointCoeff K) :
    (pointRepMap φ).hom (A.pointRepEquiv P) = B.pointRepEquiv (pointCoeffMap K φ P) :=
  galRepOfModuleMap_hom_galRepOfModuleEquiv _ _ P

/-- **The comparison `pointRepH1Equiv` is natural in the abelian variety**: it carries the map on
explicit classes of `φ` on `A(Kˢ)` to the map induced by `pointRepMap φ`. -/
theorem pointRepH1Equiv_explicitCoeff1 (φ : A ⟶ B)
    (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) :
    B.pointRepH1Equiv (explicitCoeff1 _ _ (pointCoeffMap K φ) continuous_of_discreteTopology x) =
      ((continuousCohomologyFunctor _ _ 1).map (pointRepMap φ)).hom (A.pointRepH1Equiv x) :=
  galRepOfModuleH1Equiv_explicitCoeff1 _ (pointCoeffMap K φ) (fun _ ↦ rfl) x

/-- Morphisms out of `A.pointRep` are determined by their values on `A(Kˢ)`. -/
theorem pointRep_hom_ext {X : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)} {f g : A.pointRep ⟶ X}
    (h : ∀ P, f.hom (A.pointRepEquiv P) = g.hom (A.pointRepEquiv P)) : f = g :=
  galRepOfModule_hom_ext h

@[simp]
theorem pointRepMap_id : pointRepMap (𝟙 A) = 𝟙 A.pointRep :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_id]
    exact (TopRep.id_apply _ _).symm

/-- The map of representations is functorial in the abelian variety. -/
theorem pointRepMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    pointRepMap (φ ≫ ψ) = pointRepMap φ ≫ pointRepMap ψ :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_comp]
    exact ((congrArg _ (pointRepMap_hom_pointRepEquiv φ P)).trans
      (pointRepMap_hom_pointRepEquiv ψ _)).symm

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps of
representations. -/
@[simp]
theorem pointRepMap_mul (φ ψ : A ⟶ B) : pointRepMap (φ * ψ) = pointRepMap φ + pointRepMap ψ :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_mul, map_add, TopRep.hom_add]
    exact congrArg₂ (· + ·) (pointRepMap_hom_pointRepEquiv φ P).symm
      (pointRepMap_hom_pointRepEquiv ψ P).symm

/-- The trivial homomorphism induces the zero map of representations. -/
@[simp]
theorem pointRepMap_one : pointRepMap (1 : A ⟶ B) = 0 :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_one, DistribMulActionHom.zero_apply, map_zero,
      TopRep.hom_zero]
    rfl

/-- The endomorphism `[n]` acts on `A(Kˢ)` as multiplication by `n`. -/
@[simp]
theorem pointRepMap_mulBy (n : ℤ) : pointRepMap (mulBy A n) = n • 𝟙 A.pointRep :=
  pointRep_hom_ext fun P ↦ by
    rw [pointRepMap_hom_pointRepEquiv, pointCoeffMap_mulBy, map_zsmul, TopRep.hom_zsmul_apply]
    exact congrArg (n • ·) (TopRep.id_apply _ _).symm

end TauCeti.AlgebraicGeometry.AbelianVariety
