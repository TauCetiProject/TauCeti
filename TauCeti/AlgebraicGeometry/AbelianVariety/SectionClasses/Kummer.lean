/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.SectionClasses
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Kummer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
public import TauCeti.Topology.Algebra.GroupExtension.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Section classes of an abelian variety and Kummer classes

Let `A` be an abelian variety over a field `k` with separable closure `kˢ`, and let `φ : B ⟶ A` be
an étale homomorphism of abelian varieties, for instance `[n] : A ⟶ A` for `n` invertible in `k`.
Take the zero of `A(kˢ)` as base point. The geometric fundamental group `π₁(A_kˢ, 0)` acts on the
fibre `B(kˢ)[φ]` of `φ` over zero by translations, which gives a surjective homomorphism
`θ : π₁(A_kˢ, 0) → B(kˢ)[φ]` (`AbelianVariety.kummerHom`). Its kernel is normal in `π₁(A, 0)`, and
the quotient is an extension

`1 → B(kˢ)[φ] → π₁(A, 0) / ker θ → Gal(kˢ/k) → 1`

(`AbelianVariety.kummerExtension`), which is split by the image of the Galois section of
`0 ∈ A(k)`. Measuring sections from this one, the conjugacy classes of continuous sections of the
quotient extension are the elements of `H¹(k, B[φ])` (`AbelianVariety.kummerClassesEquivH1`).

The main theorem is that **the class of Galois sections `κ_A(P)` of a point `P ∈ A(k)` goes to the
Kummer class of `P`** (`AbelianVariety.kummerClassesEquivH1_toKummerClasses_sectionClass`). The sign
is that of the cocycle `σ ↦ σ Q - Q`, for `Q ∈ B(kˢ)` with `φ(Q) = P`, and the difference of the
sections is `s_P(σ) * s₀(σ)⁻¹`. Consequently two points `P, Q ∈ A(k)` have conjugate sections in the
quotient exactly when `P - Q ∈ φ(B(k))`, and for `φ = [n]` exactly when `P - Q ∈ n A(k)`.

## Main definitions

* `AbelianVariety.galoisExtension`: the extension `1 → π₁(A_kˢ, 0) → π₁(A, 0) → Gal(kˢ/k) → 1`.
* `AbelianVariety.zeroSplitting`: its splitting given by the rational point `0`.
* `AbelianVariety.kummerHom`: the homomorphism `π₁(A_kˢ, 0) → B(kˢ)[φ]`.
* `AbelianVariety.kummerKer`: its kernel, as a subgroup of `π₁(A, 0)`.
* `AbelianVariety.kummerExtension`: the quotient extension of the Galois group by `B(kˢ)[φ]`.
* `AbelianVariety.kummerClassesEquivH1`: its classes of continuous sections as `H¹(k, B[φ])`.
* `AbelianVariety.toKummerClasses`: the map from `Sect(A/k)` to these classes.

## Main results

* `AbelianVariety.kummerHom_surjective` and `AbelianVariety.kummerHom_conjAct_zeroSplitting`:
  surjectivity and Galois equivariance of `θ`.
* `AbelianVariety.exists_kummerHom_eq_smul_sub`: the difference of the sections of `P` and `0` is
  the cocycle `σ ↦ σ Q - Q`.
* `AbelianVariety.kummerClassesEquivH1_toKummerClasses_sectionClass`: the class of `P` goes to its
  Kummer class.
* `AbelianVariety.toKummerClasses_sectionClass_eq_iff` and
  `AbelianVariety.toKummerClasses_mulBy_sectionClass_eq_iff`: equality of classes in the quotient is
  congruence modulo `φ(B(k))`, respectively modulo `n A(k)`.

## References

* J. Stix, *On cuspidal sections of algebraic fundamental groups*, arXiv:0809.0017v1 (2008),
  Appendix B, Proposition 44.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory GroupExtension
open scoped CategoryTheory.MonObj CategoryTheory.Over

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open FiniteEtaleScheme ContCohomology
open scoped Hom

universe u

variable {k : Type u} [Field k]

section Extension

variable (A : AbelianVariety k)

/-- The zero of `A(kˢ)`, as a geometric point of `A_kˢ`. -/
noncomputable def geometricZero : Spec (.of (SeparableClosure k)) ⟶
    Limits.pullback A.toOver.hom (Spec.algebraMap k (SeparableClosure k)) :=
  Limits.pullbackSection A.toOver.hom (Spec.algebraMap k (SeparableClosure k))
    (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left
      (Over.w (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver))

@[simp]
theorem geometricZero_fst :
    A.geometricZero ≫ Limits.pullback.fst A.toOver.hom (Spec.algebraMap k (SeparableClosure k)) =
      (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left :=
  Limits.pullbackSection_fst _ _ _ _

@[simp]
theorem geometricZero_snd :
    A.geometricZero ≫ Limits.pullback.snd A.toOver.hom (Spec.algebraMap k (SeparableClosure k)) =
      𝟙 _ :=
  Limits.pullbackSection_snd _ _ _ _

/-- The zero section, over `kˢ`, is the zero of `A(kˢ)`. -/
theorem algebraMap_comp_zeroSection :
    Spec.algebraMap k (SeparableClosure k) ≫ A.zeroSection =
      (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left := by
  rw [Hom.one_def, Over.comp_left, Over.toUnit_left]
  rfl

/-- **The fundamental group extension of an abelian variety** at the zero of `A(kˢ)`:
`1 → π₁(A_kˢ, 0) → π₁(A, 0) → Gal(kˢ/k) → 1`. -/
noncomputable def galoisExtension :
    GroupExtension (Aut (fiber A.geometricZero))
      (Aut (fiber (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left))
      (AbsoluteGaloisGroup k) :=
  (arithmeticExtension A.toOver.hom A.geometricZero_fst (Over.w _)).relabelQuotient
    (autFiberEquivGal (Iso.refl _)).toMulEquiv

/-- The inclusion of `galoisExtension` is induced by the projection `A_kˢ ⟶ A`. -/
@[simp]
theorem galoisExtension_inl_apply (δ : Aut (fiber A.geometricZero)) :
    A.galoisExtension.inl δ = mapAutFiber (Limits.pullback.fst A.toOver.hom
      (Spec.algebraMap k (SeparableClosure k))) A.geometricZero_fst δ := by
  rw [galoisExtension, relabelQuotient_inl, arithmeticExtension_inl_apply]

/-- The projection of `galoisExtension` is induced by the structure morphism of `A`. -/
theorem galoisExtension_rightHom_apply
    (τ : Aut (fiber (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left)) :
    A.galoisExtension.rightHom τ =
      autFiberEquivGal (Iso.refl _) (mapAutFiber A.toOver.hom (Over.w _) τ) := by
  rw [galoisExtension, relabelQuotient_rightHom, MonoidHom.comp_apply,
    arithmeticExtension_rightHom_apply]
  rfl

theorem continuous_galoisExtension_inl : Continuous A.galoisExtension.inl := by
  rw [galoisExtension, relabelQuotient_inl]
  exact (isInducing_arithmeticExtension_inl _ _ _).continuous

theorem continuous_galoisExtension_rightHom : Continuous A.galoisExtension.rightHom :=
  ((autFiberEquivGal (Iso.refl _)).continuous.comp
    (mapAutFiber A.toOver.hom (Over.w _)).continuous).congr fun τ ↦
      (A.galoisExtension_rightHom_apply τ).symm

/-- The loop of `Spec k` at `Spec kˢ` with Galois automorphism `σ`. -/
theorem autFiberEquivGal_refl_symm_apply (σ : AbsoluteGaloisGroup k) :
    (autFiberEquivGal (Iso.refl (fiber (Spec.algebraMap k (SeparableClosure k))))).symm σ =
      toAut (fiber (Spec.algebraMap k (SeparableClosure k))) _ σ := by
  rw [autFiberEquivGal_symm_apply]
  exact Aut.ext (by simp [Iso.conjAut_apply])

/-- **The Galois section of the rational point `0`**, for the constant étale path. -/
noncomputable def zeroSplitting : A.galoisExtension.Splitting where
  toMonoidHom := (mapAutFiber A.zeroSection A.algebraMap_comp_zeroSection).toMonoidHom.comp
    (toAut (fiber (Spec.algebraMap k (SeparableClosure k))) (AbsoluteGaloisGroup k))
  rightInverse_rightHom σ := by
    rw [galoisExtension_rightHom_apply, ← ContinuousMulEquiv.eq_symm_apply,
      autFiberEquivGal_refl_symm_apply]
    exact mapAutFiber_mapAutFiber_of_comp_eq_id A.zeroSection_comp_toOver_hom _ _ _

/-- The Galois section of `0` is the homomorphism induced by the zero section of `A`. -/
theorem zeroSplitting_apply (σ : AbsoluteGaloisGroup k) :
    A.zeroSplitting σ = mapAutFiber A.zeroSection A.algebraMap_comp_zeroSection
      (toAut (fiber (Spec.algebraMap k (SeparableClosure k))) _ σ) :=
  (rfl)

theorem continuous_zeroSplitting : Continuous A.zeroSplitting :=
  ((mapAutFiber A.zeroSection A.algebraMap_comp_zeroSection).continuous.comp
    (autFiberEquivGal (Iso.refl _)).symm.continuous).congr fun σ ↦
      congrArg (mapAutFiber A.zeroSection A.algebraMap_comp_zeroSection)
        (autFiberEquivGal_refl_symm_apply σ)

end Extension

section Kummer

variable {A B : AbelianVariety k} (φ : B ⟶ A) [Etale (Hom.toSchemeHom φ)]

/-- An étale homomorphism of abelian varieties is finite. -/
theorem isFinite_toSchemeHom_of_etale : IsFinite (Hom.toSchemeHom φ) :=
  .of_isProper_of_locallyQuasiFinite _

attribute [local instance] isFinite_toSchemeHom_of_etale

omit [Etale (Hom.toSchemeHom φ)] in
private theorem pointCoeffMap_pointCoeffEquiv_eq_zero_iff
    {Q : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ B.toOver} :
    pointCoeffMap k φ (B.pointCoeffEquiv k (.ofMul Q)) = 0 ↔ Q ≫ Hom.toOverHom φ = 1 := by
  rw [← (A.pointCoeffEquiv k).symm.injective.eq_iff, pointCoeffEquiv_symm_pointCoeffMap,
    AddEquiv.symm_apply_apply, map_zero, ← Additive.toMul.injective.eq_iff, Points.toMul_mapHom,
    toMul_ofMul, toMul_zero]

omit [Etale (Hom.toSchemeHom φ)] in
/-- The kernel of `φ` on `B(kˢ)`, as a group of morphisms over `k`, is the Galois module
`KerCoeff k φ`. -/
private noncomputable def kerEquiv :
    (IsMonHom.monoidHom (Hom.toOverHom φ)
      (Over.mk (Spec.algebraMap k (SeparableClosure k)))).ker ≃* Multiplicative (KerCoeff k φ) where
  toFun t := .ofAdd ⟨B.pointCoeffEquiv k (.ofMul t.val),
    (pointCoeffMap_pointCoeffEquiv_eq_zero_iff φ).2 t.property⟩
  invFun Q := ⟨((B.pointCoeffEquiv k).symm Q.toAdd.val).toMul,
    (pointCoeffMap_pointCoeffEquiv_eq_zero_iff φ).1 <| by
      rw [ofMul_toMul, AddEquiv.apply_symm_apply]
      exact Q.toAdd.property⟩
  left_inv t := Subtype.ext <| congrArg Additive.toMul <|
    (B.pointCoeffEquiv k).symm_apply_apply (.ofMul t.val)
  right_inv Q := Multiplicative.toAdd.injective <| Subtype.ext <|
    (B.pointCoeffEquiv k).apply_symm_apply Q.toAdd.val
  map_mul' t t' := Multiplicative.toAdd.injective <| Subtype.ext <| by
    rw [toAdd_mul, AddSubgroup.coe_add]
    simp only [toAdd_ofAdd, Subgroup.coe_mul, ofMul_mul, map_add]

/-- **The homomorphism `π₁(A_kˢ, 0) → B(kˢ)[φ]`** of an étale homomorphism `φ : B ⟶ A`, given by the
action of `π₁(A_kˢ, 0)` on the point `0` of the fibre of `φ` over zero
(`AbelianVariety.symm_coe_kummerHom`). The group `B(kˢ)[φ]` is written multiplicatively. -/
noncomputable def kummerHom :
    Aut (fiber A.geometricZero) →ₜ* Multiplicative (KerCoeff k φ) where
  toMonoidHom := (kerEquiv φ).toMonoidHom.comp
    (kerPointsHom A.geometricZero_fst A.geometricZero_snd (Hom.toOverHom φ))
  continuous_toFun := ((isLocallyConstant_kerPointsHom A.geometricZero_fst A.geometricZero_snd
    (Hom.toOverHom φ)).comp (kerEquiv φ)).continuous

/-- The value of `kummerHom` is that of `kerPointsHom`, as a point of `B` over `kˢ`. -/
theorem symm_coe_kummerHom (δ : Aut (fiber A.geometricZero)) :
    ((B.pointCoeffEquiv k).symm (kummerHom φ δ).toAdd.val).toMul =
      (kerPointsHom A.geometricZero_fst A.geometricZero_snd (Hom.toOverHom φ) δ).val :=
  congrArg Additive.toMul ((B.pointCoeffEquiv k).symm_apply_apply _)

/-- **Naturality in the cover**: for homomorphisms `ψ : C ⟶ B` and `φ : B ⟶ A`, the map
`ψ : C(kˢ)[ψ ≫ φ] → B(kˢ)[φ]` sends `kummerHom (ψ ≫ φ)` to `kummerHom φ`. -/
theorem pointCoeffMap_kummerHom_comp {C : AbelianVariety k} (ψ : C ⟶ B)
    [Etale (Hom.toSchemeHom (ψ ≫ φ))] (δ : Aut (fiber A.geometricZero)) :
    pointCoeffMap k ψ (kummerHom (ψ ≫ φ) δ).toAdd.val = (kummerHom φ δ).toAdd.val := by
  refine (B.pointCoeffEquiv k).symm.injective (Additive.toMul.injective ?_)
  rw [pointCoeffEquiv_symm_pointCoeffMap, Points.toMul_mapHom, symm_coe_kummerHom,
    symm_coe_kummerHom]
  have : IsFinite (Hom.toOverHom ψ ≫ Hom.toOverHom φ).left :=
    isFinite_toSchemeHom_of_etale (ψ ≫ φ)
  have : Etale (Hom.toOverHom ψ ≫ Hom.toOverHom φ).left := ‹Etale (Hom.toSchemeHom (ψ ≫ φ))›
  exact kerPointsHom_comp A.geometricZero_fst A.geometricZero_snd (Hom.toOverHom φ)
    (Hom.toOverHom ψ) δ

/-- **The homomorphism `π₁(A_kˢ, 0) → B(kˢ)[φ]` is surjective**, as `B_kˢ` is connected. -/
theorem kummerHom_surjective : Function.Surjective (kummerHom φ) :=
  (kerEquiv φ).surjective.comp (kerPointsHom_surjective _ _ _)

/-- **Galois equivariance**: conjugation by the Galois section of `0` on `π₁(A_kˢ, 0)` is the Galois
action on `B(kˢ)[φ]`. -/
@[simp]
theorem kummerHom_conjAct_zeroSplitting (σ : AbsoluteGaloisGroup k)
    (δ : Aut (fiber A.geometricZero)) :
    kummerHom φ (A.galoisExtension.conjAct (A.zeroSplitting σ) δ) = σ • kummerHom φ δ := by
  refine Multiplicative.toAdd.injective <| Subtype.ext <|
    (B.pointCoeffEquiv k).symm.injective <| Additive.toMul.injective ?_
  rw [symm_coe_kummerHom]
  refine (coe_kerPointsHom_eq_smul _ _ _ A.algebraMap_comp_zeroSection σ (δ := δ) ?_).trans ?_
  · rw [← galoisExtension_inl_apply, inl_conjAct_comm, galoisExtension_inl_apply,
      zeroSplitting_apply]
  · rw [← symm_coe_kummerHom, ← toMul_pointCoeffEquiv_symm_smul]
    rfl

/-- The kernel of `kummerHom` is stable under conjugation by `π₁(A, 0)`. -/
private theorem kummerHom_conjAct_eq_one
    (τ : Aut (fiber (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left))
    (δ : Aut (fiber A.geometricZero)) (h : kummerHom φ δ = 1) :
    kummerHom φ (A.galoisExtension.conjAct τ δ) = 1 := by
  -- Write `τ` as the product of a loop of `A_kˢ` and a value of the Galois section of `0`.
  obtain ⟨ε, hε⟩ : τ * (A.zeroSplitting (A.galoisExtension.rightHom τ))⁻¹ ∈
      A.galoisExtension.inl.range := by
    rw [A.galoisExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      Splitting.rightHom_splitting, mul_inv_cancel]
  have key : A.galoisExtension.conjAct τ δ =
      ε * A.galoisExtension.conjAct (A.zeroSplitting (A.galoisExtension.rightHom τ)) δ * ε⁻¹ :=
    A.galoisExtension.inl_injective <| by
      rw [map_mul, map_mul, map_inv, inl_conjAct_comm, inl_conjAct_comm, hε]
      group
  rw [key, map_mul, map_mul, map_inv, kummerHom_conjAct_zeroSplitting, h, smul_one, mul_one,
    mul_inv_cancel]

/-- The kernel of `kummerHom φ`, as a subgroup of `π₁(A, 0)`. -/
noncomputable abbrev kummerKer :
    Subgroup (Aut (fiber
      (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left)) :=
  (kummerHom φ).toMonoidHom.ker.map A.galoisExtension.inl

/-- The kernel of `kummerHom φ` is a normal subgroup of `π₁(A, 0)`. -/
instance normal_kummerKer : (kummerKer φ).Normal :=
  A.galoisExtension.normal_map_ker_inl (kummerHom_conjAct_eq_one φ)

/-- **The quotient of the fundamental group extension of `A` by the kernel of `φ`**: the extension
`1 → B(kˢ)[φ] → π₁(A, 0) / ker θ → Gal(kˢ/k) → 1`, for the homomorphism `θ = kummerHom φ` from
`π₁(A_kˢ, 0)` to `B(kˢ)[φ]`. -/
noncomputable def kummerExtension :
    GroupExtension (Multiplicative (KerCoeff k φ))
      (Aut (fiber (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left) ⧸
        kummerKer φ) (AbsoluteGaloisGroup k) :=
  A.galoisExtension.pushoutOfSurjective (f := (kummerHom φ).toMonoidHom) (kummerHom_surjective φ)

/-- The quotient map from `π₁(A, 0)` to the middle group of `kummerExtension` is `kummerHom` on the
kernels. -/
@[simp]
theorem kummerExtension_inl_kummerHom (δ : Aut (fiber A.geometricZero)) :
    (kummerExtension φ).inl (kummerHom φ δ) = (A.galoisExtension.inl δ : _ ⧸ kummerKer φ) :=
  A.galoisExtension.pushoutOfSurjective_inl_apply (kummerHom_surjective φ) δ

/-- The quotient map from `π₁(A, 0)` to the middle group of `kummerExtension` covers the identity of
the Galois group. -/
@[simp]
theorem kummerExtension_rightHom_mk
    (τ : Aut (fiber (1 : Over.mk (Spec.algebraMap k (SeparableClosure k)) ⟶ A.toOver).left)) :
    (kummerExtension φ).rightHom (τ : _ ⧸ kummerKer φ) = A.galoisExtension.rightHom τ :=
  A.galoisExtension.pushoutOfSurjective_rightHom_mk (kummerHom_surjective φ) τ

/-- The projection of `kummerExtension` to the Galois group is continuous. -/
theorem continuous_kummerExtension_rightHom : Continuous (kummerExtension φ).rightHom :=
  A.galoisExtension.continuous_pushoutOfSurjective_rightHom (kummerHom_surjective φ)
    A.continuous_galoisExtension_rightHom

/-- The inclusion of `B(kˢ)[φ]` in the middle group of `kummerExtension` is a closed embedding. -/
theorem isClosedEmbedding_kummerExtension_inl :
    Topology.IsClosedEmbedding (kummerExtension φ).inl :=
  A.galoisExtension.isClosedEmbedding_pushoutOfSurjective_inl (kummerHom_surjective φ)
    A.continuous_galoisExtension_inl (kummerHom φ).continuous

/-- The splitting of `kummerExtension` given by the rational point `0`. -/
noncomputable def kummerZeroSplitting : (kummerExtension φ).Splitting :=
  A.zeroSplitting.map (QuotientGroup.mk' _) (kummerExtension_rightHom_mk φ)

@[simp]
theorem kummerZeroSplitting_apply (σ : AbsoluteGaloisGroup k) :
    kummerZeroSplitting φ σ = (A.zeroSplitting σ : _ ⧸ kummerKer φ) := by
  rw [kummerZeroSplitting]
  exact congrFun (Splitting.coe_map _ _ _) σ

theorem continuous_kummerZeroSplitting : Continuous (kummerZeroSplitting φ) :=
  (QuotientGroup.continuous_mk.comp A.continuous_zeroSplitting).congr fun σ ↦
    (kummerZeroSplitting_apply φ σ).symm

/-- Conjugation by the splitting of `0` is the Galois action on `B(kˢ)[φ]`. -/
theorem kummerExtension_conjAct_kummerZeroSplitting (σ : AbsoluteGaloisGroup k)
    (Q : Multiplicative (KerCoeff k φ)) :
    (kummerExtension φ).conjAct (kummerZeroSplitting φ σ) Q = σ • Q := by
  obtain ⟨δ, rfl⟩ := kummerHom_surjective φ Q
  refine (kummerExtension φ).inl_injective ?_
  rw [inl_conjAct_comm, kummerZeroSplitting_apply, kummerExtension_inl_kummerHom,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← inl_conjAct_comm,
    ← kummerExtension_inl_kummerHom, kummerHom_conjAct_zeroSplitting]

/-- **The classes of continuous sections of `kummerExtension φ` are `H¹(k, B[φ])`**: the class of a
section `t` goes to the class of the cocycle `σ ↦ t(σ) * s(σ)⁻¹`, where `s` is the splitting given
by `0 ∈ A(k)`. -/
noncomputable def kummerClassesEquivH1 :
    (kummerExtension φ).ContinuousConjClasses ≃ H1 (AbsoluteGaloisGroup k) (KerCoeff k φ) :=
  ((kummerZeroSplitting φ).continuousNonabelianH1Equiv
    (fun σ Q ↦ (kummerExtension_conjAct_kummerZeroSplitting φ σ Q).symm)
    (isClosedEmbedding_kummerExtension_inl φ).isInducing (continuous_kummerZeroSplitting φ)).trans
      (NonabelianH1.additiveEquiv _ _)

/-- If the difference of a continuous section `t` and the splitting given by `0` is a function `z`
with values in `B(kˢ)[φ]`, then `z` is a continuous cocycle, and `kummerClassesEquivH1` sends the
class of `t` to the class of `z`. -/
theorem kummerClassesEquivH1_mk (t : (kummerExtension φ).Splitting) (ht : Continuous t)
    (z : Z1 (AbsoluteGaloisGroup k) (KerCoeff k φ))
    (hz : ∀ σ, (kummerExtension φ).inl (.ofAdd (z.val σ)) = t σ * (kummerZeroSplitting φ σ)⁻¹) :
    kummerClassesEquivH1 φ (ContinuousConjClasses.mk t ht) = H1pi _ _ z := by
  rw [kummerClassesEquivH1, Equiv.trans_apply, Splitting.continuousNonabelianH1Equiv_mk,
    NonabelianH1.additiveEquiv_mk]
  refine congrArg _ (Subtype.ext (funext fun σ ↦ ?_))
  refine (NonabelianH1.Cocycle.additiveEquiv_apply _ σ).trans ?_
  refine Multiplicative.ofAdd.injective ((kummerExtension φ).inl_injective ?_)
  rw [hz, ofAdd_toAdd, Splitting.inl_toCocycleOf]

/-- The class of the splitting given by `0` goes to zero. -/
@[simp]
theorem kummerClassesEquivH1_mk_kummerZeroSplitting :
    kummerClassesEquivH1 φ (ContinuousConjClasses.mk (kummerZeroSplitting φ)
      (continuous_kummerZeroSplitting φ)) = 0 := by
  rw [kummerClassesEquivH1, Equiv.trans_apply, Splitting.continuousNonabelianH1Equiv_mk_self,
    NonabelianH1.additiveEquiv_one]

/-! ### Rational points -/

/-- **The difference of the Galois sections of `P` and `0` is the Kummer cocycle of `P`.** Let `s_P`
be the Galois section of `P ∈ A(k)` given by an étale path `γ` of `A_kˢ` from `P` to `0`. There is a
point `Q ∈ B(kˢ)` with `φ(Q) = P` such that `kummerHom φ` sends `s_P(σ) * s₀(σ)⁻¹` to `σ Q - Q`, for
every `σ` in the Galois group. -/
theorem exists_kummerHom_eq_smul_sub (P : A.Points k)
    (γ : fiber (Limits.pullbackSection A.toOver.hom (Spec.algebraMap k (SeparableClosure k))
      (Spec.algebraMap k (SeparableClosure k) ≫ P.toMul.left)
      (by rw [Category.assoc, Points.toMul_left_comp_hom, Category.comp_id])) ≅
        fiber A.geometricZero) :
    ∃ Q : B.PointCoeff k, pointCoeffMap k φ Q = A.basePointCoeff k P ∧
      ∀ (σ : AbsoluteGaloisGroup k) (δ : Aut (fiber A.geometricZero)),
        A.galoisExtension.inl δ =
          rationalPointSection A.toOver.hom _ P.toMul.left (Points.toMul_left_comp_hom P)
            A.geometricZero_fst (Over.w _) γ
              (toAut (fiber (Spec.algebraMap k (SeparableClosure k))) _ σ) *
            (A.zeroSplitting σ)⁻¹ →
        ((kummerHom φ δ).toAdd : B.PointCoeff k) = σ • Q - Q := by
  obtain ⟨b, hb, h⟩ := exists_coe_kerPointsHom_eq A.geometricZero_fst A.geometricZero_snd
    (Hom.toOverHom φ) A.algebraMap_comp_zeroSection P.toMul.left (Points.toMul_left_comp_hom P)
    (Points.toMul_map_left (IsScalarTower.toAlgHom k k (SeparableClosure k)) P).symm γ
  refine ⟨B.pointCoeffEquiv k (.ofMul b), (A.pointCoeffEquiv k).symm.injective ?_, fun σ δ hδ ↦ ?_⟩
  · rw [pointCoeffEquiv_symm_pointCoeffMap, AddEquiv.symm_apply_apply, basePointCoeff_apply,
      AddEquiv.symm_apply_apply]
    exact Additive.toMul.injective ((Points.toMul_mapHom φ _).trans hb)
  · refine (B.pointCoeffEquiv k).symm.injective (Additive.toMul.injective ?_)
    rw [symm_coe_kummerHom, h σ δ (by rw [← galoisExtension_inl_apply, hδ, zeroSplitting_apply]),
      map_sub, toMul_sub, toMul_pointCoeffEquiv_symm_smul, AddEquiv.symm_apply_apply, toMul_ofMul,
      div_eq_mul_inv, mul_comm]

section BasePoint

variable {Ω K : Type u} [Field Ω] [IsSepClosed Ω] [Field K] [IsSepClosed K] [Algebra k K]
  [Algebra.IsAlgebraic k K]
  {x : Spec (.of Ω) ⟶ Limits.pullback A.toOver.hom (Spec.algebraMap k K)}
  {x' : Spec (.of Ω) ⟶ A.toScheme} {y : Spec (.of Ω) ⟶ Spec (.of k)}
  (hx : x ≫ Limits.pullback.fst A.toOver.hom (Spec.algebraMap k K) = x')
  (hy : x' ≫ A.toOver.hom = y)

/-- **The map from classes of Galois sections of `A` to classes of sections of the quotient
`kummerExtension φ`**: change the base point to the zero of `A(kˢ)`, and compose with the quotient
map. -/
noncomputable def toKummerClasses (c : SectionClasses A.toOver.hom hx hy) :
    (kummerExtension φ).ContinuousConjClasses :=
  ContinuousConjClasses.mapOfMulEquiv
    (S := arithmeticExtension A.toOver.hom A.geometricZero_fst (Over.w _))
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ (autFiberEquivGal (Iso.refl _))
    (fun τ ↦ (kummerExtension_rightHom_mk φ τ).trans
      ((A.galoisExtension_rightHom_apply τ).trans
        (congrArg _ (arithmeticExtension_rightHom_apply _ _ _ τ).symm)))
    (SectionClasses.basePointEquiv hx hy A.geometricZero_fst (Over.w _) c)

/-- The map `toKummerClasses` is compatible with the change of base point. -/
@[simp]
theorem toKummerClasses_basePointEquiv {Ω' K' : Type u} [Field Ω'] [IsSepClosed Ω'] [Field K']
    [IsSepClosed K'] [Algebra k K'] [Algebra.IsAlgebraic k K']
    {w : Spec (.of Ω') ⟶ Limits.pullback A.toOver.hom (Spec.algebraMap k K')}
    {w' : Spec (.of Ω') ⟶ A.toScheme} {z : Spec (.of Ω') ⟶ Spec (.of k)}
    (hw : w ≫ Limits.pullback.fst A.toOver.hom (Spec.algebraMap k K') = w')
    (hz : w' ≫ A.toOver.hom = z) (c : SectionClasses A.toOver.hom hx hy) :
    toKummerClasses φ hw hz (SectionClasses.basePointEquiv hx hy hw hz c) =
      toKummerClasses φ hx hy c := by
  rw [toKummerClasses, toKummerClasses, SectionClasses.basePointEquiv_basePointEquiv]

/-- **The class of Galois sections of a rational point goes to its Kummer class.** For an étale
homomorphism `φ : B ⟶ A` and `P ∈ A(k)`, the image of `κ_A(P)` in the classes of sections of
`kummerExtension φ`, which are the elements of `H¹(k, B[φ])`, is the Kummer class of `P`. -/
@[simp]
theorem kummerClassesEquivH1_toKummerClasses_sectionClass (P : A.Points k) :
    kummerClassesEquivH1 φ (toKummerClasses φ hx hy (sectionClass hx hy P)) = kummerMap k φ P := by
  obtain ⟨γ⟩ := nonempty_fiber_iso (Limits.pullbackSection A.toOver.hom
    (Spec.algebraMap k (SeparableClosure k))
    (Spec.algebraMap k (SeparableClosure k) ≫ P.toMul.left)
    (by rw [Category.assoc, Points.toMul_left_comp_hom, Category.comp_id])) A.geometricZero
  obtain ⟨Q, hQ, h⟩ := exists_kummerHom_eq_smul_sub φ P γ
  -- The difference of the sections of `P` and `0` comes from the geometric fundamental group.
  have hex (σ : AbsoluteGaloisGroup k) : ∃ δ : Aut (fiber A.geometricZero),
      A.galoisExtension.inl δ =
        rationalPointSection A.toOver.hom _ P.toMul.left (Points.toMul_left_comp_hom P)
          A.geometricZero_fst (Over.w _) γ
            (toAut (fiber (Spec.algebraMap k (SeparableClosure k))) _ σ) *
          (A.zeroSplitting σ)⁻¹ := by
    rw [← MonoidHom.mem_range, A.galoisExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      map_mul, map_inv, Splitting.rightHom_splitting, galoisExtension_rightHom_apply,
      mapAutFiber_rationalPointSection, ← autFiberEquivGal_refl_symm_apply,
      ContinuousMulEquiv.apply_symm_apply, mul_inv_cancel]
  choose δ hδ using hex
  rw [kummerMap_eq_H1pi (z := fun σ ↦ (kummerHom φ (δ σ)).toAdd) hQ fun σ ↦ h σ _ (hδ σ),
    toKummerClasses, sectionClass_def, SectionClasses.basePointEquiv_sectionClass,
    sectionClass_eq_mk _ _ _ _ _ γ]
  refine (congrArg _ (ContinuousConjClasses.mapOfMulEquiv_mk _ _ _ _ _)).trans ?_
  refine kummerClassesEquivH1_mk φ _ _ _ fun σ ↦ ?_
  rw [ofAdd_toAdd, kummerExtension_inl_kummerHom, hδ, kummerZeroSplitting_apply,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← autFiberEquivGal_refl_symm_apply]
  refine congrArg (· * _) ((Splitting.mapOfMulEquiv_apply _ _ _ _ _).trans ?_).symm
  exact congrArg QuotientGroup.mk (congrFun (coe_rationalPointSplitting _ _ _ _ _ γ) _)

/-- **Sections in the quotient detect congruence modulo `φ(B(k))`.** The Galois sections of two
points `P, Q ∈ A(k)` become conjugate in `kummerExtension φ` exactly when `P - Q ∈ φ(B(k))`. -/
theorem toKummerClasses_sectionClass_eq_iff {P Q : A.Points k} :
    toKummerClasses φ hx hy (sectionClass hx hy P) =
        toKummerClasses φ hx hy (sectionClass hx hy Q) ↔
      ∃ R : B.Points k, Points.mapHom k φ R = P - Q := by
  rw [← (kummerClassesEquivH1 φ).injective.eq_iff,
    kummerClassesEquivH1_toKummerClasses_sectionClass,
    kummerClassesEquivH1_toKummerClasses_sectionClass, ← sub_eq_zero, ← map_sub,
    kummerMap_eq_zero_iff]

/-- **The case of multiplication by `n`**: let `[n]` be étale, as it is for `n` invertible in `k`
(`AbelianVariety.etale_mulBy_of_intCast_ne_zero`). The Galois sections of two points `P, Q ∈ A(k)`
become conjugate in the quotient extension of the Galois group by `A(kˢ)[n]` exactly when
`P - Q ∈ n A(k)`. -/
theorem toKummerClasses_mulBy_sectionClass_eq_iff {n : ℤ} [Etale (Hom.toSchemeHom (mulBy A n))]
    {P Q : A.Points k} :
    toKummerClasses (mulBy A n) hx hy (sectionClass hx hy P) =
        toKummerClasses (mulBy A n) hx hy (sectionClass hx hy Q) ↔
      ∃ R : A.Points k, n • R = P - Q := by
  simp only [toKummerClasses_sectionClass_eq_iff, Points.mapHom_mulBy]

end BasePoint

end Kummer

end TauCeti.AlgebraicGeometry.AbelianVariety
