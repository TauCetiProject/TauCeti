/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Filtration
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Grading
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct
import TauCeti.Algebra.Module.GradedModule.HomogeneousPart

/-!
# The associated graded of a filtered tensor automorphism

A cocharacter `l` of an affine group with coordinate algebra `H` over `R` grades every finite
`H`-comodule `M` by its weight spaces `Mₙ`, and filters it by the sums `Fᵃ M` of the `Mₙ` with
`n ≥ a`. Let `A` be a commutative `R`-algebra. The tensor automorphisms of `M ↦ A ⊗[R] M` that
preserve the filtration form the group `P = l.filteredTensorAut A`, and those that preserve the
grading form the group `L = l.gradedTensorAut A`, which is contained in `P`.

The weight space `Mₐ` is a complement of `Fᵃ⁺¹ M` in `Fᵃ M`. So an element `η` of `P` acts on the
associated graded, which is again `A ⊗[R] M` with its grading. This action `gr η` is a tensor
automorphism in `L`, and `η ↦ gr η` is a group homomorphism `P →* L`
(`BialgHom.filteredToGradedTensorAut`) that is the identity on `L`. If `A` is a ring, then the
kernel is the group `U = l.trivialOnGradedTensorAut A` of the automorphisms that act as the identity
on every `Fᵃ / Fᵃ⁺¹`, and so `P / U ≃* L`. All this holds for a bialgebra over any commutative
semiring `R`.

## Main definitions

* `BialgHom.filteredToGradedTensorAut`: the homomorphism `P →* L`.
* `BialgHom.filteredTensorAutQuotientEquiv`: the isomorphism `P / U ≃* L`.
* `BialgHom.filteredToGradedTensorAutNatTrans`: over a commutative ring, the action as a
  natural transformation in commutative value algebras.

## Main results

* `BialgHom.scalarExtensionComponent_filteredToGradedTensorAut_of_mem`: if `x` has weight `a`, then
  `gr η x` is the component of `η x` of weight `a`. This determines `gr η`.
* `BialgHom.scalarExtensionComponent_sub_filteredToGradedTensorAut_mem_of_mem_weightFiltration`:
  `η` and `gr η` agree on `Fᵃ / Fᵃ⁺¹`.
* `BialgHom.filteredToGradedTensorAut_inclusion`: `gr ζ = ζ` for `ζ` in `L`.
* `BialgHom.ker_filteredToGradedTensorAut`: the kernel is `U`.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4,
  Definition 4.7 and Lemma 4.22, for a filtered fibre functor over a scheme. There the filtration
  need not be split. The results here are for a filtration split by a cocharacter, to which the
  proof of Lemma 4.22 reduces.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.Tannaka
open scoped TensorProduct

namespace BialgHom

universe u v

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

section Component

variable {A V : Type*} [CommSemiring A] [Algebra R A] [AddCommMonoid V] [Module R V]
  [Comodule R H V]

/-- The degree-zero part of an endomorphism of `A ⊗[R] V` for the grading by weights. -/
private noncomputable def gradedPart (f : Module.End A (A ⊗[R] V)) : Module.End A (A ⊗[R] V) :=
  ((l.weightGrading V).baseChange A).homogeneousPart ((l.weightGrading V).baseChange A) f 0

private theorem gradedPart_of_mem (f : Module.End A (A ⊗[R] V)) {a : ℤ} {x : A ⊗[R] V}
    (hx : x ∈ (l.cocharacterWeightSpace V a).baseChange A) :
    l.gradedPart f x = (l.cocharacterWeightProj V a).baseChange A (f x) := by
  have hx' : x ∈ ((l.weightGrading V).baseChange A).piece a := by
    rwa [InternalGrading.baseChange_piece, weightGrading_piece]
  rw [gradedPart, InternalGrading.homogeneousPart_apply_of_mem _ _ f 0 hx', add_zero,
    coe_decompose_baseChange_weightGrading]

private theorem gradedPart_baseChange_cocharacterWeightProj {f : Module.End A (A ⊗[R] V)}
    {a : ℤ} (hf : Set.MapsTo f ((l.weightFiltration V (a + 1)).baseChange A)
      ((l.weightFiltration V (a + 1)).baseChange A)) {x : A ⊗[R] V}
    (hx : x ∈ (l.weightFiltration V a).baseChange A) :
    l.gradedPart f ((l.cocharacterWeightProj V a).baseChange A x) =
      (l.cocharacterWeightProj V a).baseChange A (f x) := by
  obtain ⟨y, hy, h⟩ := l.exists_eq_baseChange_cocharacterWeightProj_add hx
  conv_rhs => rw [h, map_add, map_add,
    l.mem_baseChange_weightFiltration_iff.mp (hf hy) a (lt_add_one a), add_zero]
  exact l.gradedPart_of_mem f (l.baseChange_cocharacterWeightProj_mem a x)

private theorem mapsTo_gradedPart (f : Module.End A (A ⊗[R] V)) (a : ℤ) :
    Set.MapsTo (l.gradedPart f) ((l.cocharacterWeightSpace V a).baseChange A)
      ((l.cocharacterWeightSpace V a).baseChange A) := fun x hx ↦ by
  rw [l.gradedPart_of_mem f hx]
  exact l.baseChange_cocharacterWeightProj_mem a (f x)

private theorem decompose_eq_zero_of_mapsTo {f : Module.End A (A ⊗[R] V)}
    (hf : ∀ a, Set.MapsTo f ((l.weightFiltration V a).baseChange A)
      ((l.weightFiltration V a).baseChange A)) ⦃a b : ℤ⦄ (hab : ¬ a + 0 ≤ b) (x : A ⊗[R] V)
    (hx : x ∈ ((l.weightGrading V).baseChange A).piece a) :
    (DirectSum.decompose ((l.weightGrading V).baseChange A).piece (f x) b : A ⊗[R] V) = 0 := by
  rw [InternalGrading.baseChange_piece, weightGrading_piece] at hx
  rw [add_zero, not_le] at hab
  rw [coe_decompose_baseChange_weightGrading]
  exact l.mem_baseChange_weightFiltration_iff.mp (hf a (Submodule.baseChange_mono A
    (l.cocharacterWeightSpace_le_weightFiltration V le_rfl) hx)) b hab

private theorem gradedPart_mul {f g : Module.End A (A ⊗[R] V)}
    (hf : ∀ a, Set.MapsTo f ((l.weightFiltration V a).baseChange A)
      ((l.weightFiltration V a).baseChange A))
    (hg : ∀ a, Set.MapsTo g ((l.weightFiltration V a).baseChange A)
      ((l.weightFiltration V a).baseChange A)) :
    l.gradedPart (f * g) = l.gradedPart f * l.gradedPart g := by
  have h := InternalGrading.homogeneousPart_comp_of_not_le _ _ _
    (l.decompose_eq_zero_of_mapsTo hf) (l.decompose_eq_zero_of_mapsTo hg)
  rw [add_zero] at h
  rw [gradedPart, Module.End.mul_eq_comp, h, gradedPart, gradedPart, Module.End.mul_eq_comp]

end Component

section Semiring

variable {A : Type u} [CommSemiring A] [Algebra R A]

private theorem mapsTo_scalarExtensionComponent (η : l.filteredTensorAut A)
    (M : FGComoduleCat.{u, v, u} R H) (a : ℤ) :
    Set.MapsTo (scalarExtensionComponent R H A η M)
      ((l.weightFiltration M a).baseChange A) ((l.weightFiltration M a).baseChange A) :=
  ((l.mem_filteredTensorAut.mp η.property) M a).1

/-- The graded parts of the components at `M` of the filtered tensor automorphisms, as
automorphisms. -/
private noncomputable def gradedPartGL (M : FGComoduleCat.{u, v, u} R H) :
    l.filteredTensorAut A →* LinearMap.GeneralLinearGroup A (A ⊗[R] M) :=
  MonoidHom.toHomUnits
    { toFun η := l.gradedPart (scalarExtensionComponent R H A η M)
      map_one' := by
        rw [Subgroup.coe_one, scalarExtensionComponent_one, Module.End.one_eq_id, gradedPart]
        exact InternalGrading.homogeneousPart_eq_self _ _ _ _ (LinearMap.isHomogeneous_id _)
      map_mul' η θ := by
        rw [Subgroup.coe_mul, scalarExtensionComponent_mul, ← Module.End.mul_eq_comp,
          l.gradedPart_mul (l.mapsTo_scalarExtensionComponent η M)
            (l.mapsTo_scalarExtensionComponent θ M)] }

private theorem coe_gradedPartGL (η : l.filteredTensorAut A) (M : FGComoduleCat.{u, v, u} R H) :
    (l.gradedPartGL M η : Module.End A (A ⊗[R] M)) =
      l.gradedPart (scalarExtensionComponent R H A η M) := by
  rw [gradedPartGL, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]

private theorem gradedPartGL_natural (η : l.filteredTensorAut A)
    {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N) :
    g.hom.toLinearMap.baseChange A ∘ₗ (l.gradedPartGL M η : Module.End A (A ⊗[R] M)) =
      (l.gradedPartGL N η : Module.End A (A ⊗[R] N)) ∘ₗ g.hom.toLinearMap.baseChange A := by
  have hg := (l.isHomogeneous_weightGrading g.hom).baseChange_internalGrading A
  rw [coe_gradedPartGL, coe_gradedPartGL, gradedPart, gradedPart,
    InternalGrading.comp_homogeneousPart _ _ _ _ _ hg, scalarExtensionComponent_natural,
    InternalGrading.homogeneousPart_comp _ _ _ _ _ hg]

private theorem baseChange_cocharacterWeightProj_tensorObj {M N : FGComoduleCat.{u, v, u} R H}
    {i j : ℤ} {x : A ⊗[R] M} {y : A ⊗[R] N} (hx : x ∈ (l.weightFiltration M i).baseChange A)
    (hy : y ∈ (l.weightFiltration N j).baseChange A) :
    (l.cocharacterWeightProj (M ⊗ N : FGComoduleCat R H) (i + j)).baseChange A
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm (x ⊗ₜ[A] y)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm
        ((l.cocharacterWeightProj M i).baseChange A x ⊗ₜ[A]
          (l.cocharacterWeightProj N j).baseChange A y) :=
  -- The comodule underlying `M ⊗ N` is by definition `M ⊗[R] N` with the coaction
  -- `Comodule.tensor`, for which the formula is the general one.
  l.baseChange_cocharacterWeightProj_tmul_of_mem_weightFiltration hx hy

private theorem gradedPartGL_tensor (η : l.filteredTensorAut A)
    (M N : FGComoduleCat.{u, v, u} R H) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap.comp
        (TensorProduct.map (l.gradedPartGL M η : Module.End A (A ⊗[R] M))
          (l.gradedPartGL N η : Module.End A (A ⊗[R] N))) =
      (l.gradedPartGL (M ⊗ N : FGComoduleCat R H) η :
        Module.End A (A ⊗[R] ((M ⊗ N : FGComoduleCat R H) : Type u))).comp
          (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap := by
  refine TensorProduct.ext <| l.linearMap_ext_of_baseChange_cocharacterWeightSpace fun i x hx ↦
    l.linearMap_ext_of_baseChange_cocharacterWeightSpace fun j y hy ↦ ?_
  have hx' := Submodule.baseChange_mono A (l.cocharacterWeightSpace_le_weightFiltration M le_rfl) hx
  have hy' := Submodule.baseChange_mono A (l.cocharacterWeightSpace_le_weightFiltration N le_rfl) hy
  have hxy : (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm (x ⊗ₜ[A] y) ∈
      (l.cocharacterWeightSpace (M ⊗ N : FGComoduleCat R H) (i + j)).baseChange A := by
    have h := l.baseChange_cocharacterWeightProj_tensorObj hx' hy'
    rw [l.baseChange_cocharacterWeightProj_of_mem hx,
      l.baseChange_cocharacterWeightProj_of_mem hy] at h
    exact h ▸ l.baseChange_cocharacterWeightProj_mem _ _
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, coe_gradedPartGL]
  rw [l.gradedPart_of_mem _ hx, l.gradedPart_of_mem _ hy, l.gradedPart_of_mem _ hxy,
    scalarExtensionComponent_tensor,
    l.baseChange_cocharacterWeightProj_tensorObj (l.mapsTo_scalarExtensionComponent η M i hx')
      (l.mapsTo_scalarExtensionComponent η N j hy')]

private theorem scalarExtensionComponent_gradedPartGL (η : l.filteredTensorAut A)
    (M : FGComoduleCat.{u, v, u} R H) :
    scalarExtensionComponent R H A (monoidalAutOfComponents R H A (l.gradedPartGL · η)
      (l.gradedPartGL_natural η) (l.gradedPartGL_tensor η)) M =
        l.gradedPart (scalarExtensionComponent R H A η M) := by
  rw [scalarExtensionComponent_monoidalAutOfComponents, coe_gradedPartGL]

variable (A) in
/-- The associated graded `gr η` of a filtered tensor automorphism `η`. It sends a vector `x` of
weight `a` to the component of `η x` of weight `a`, so it is the action of `η` on the quotients
`Fᵃ / Fᵃ⁺¹`, transported to the weight spaces. -/
noncomputable def filteredToGradedTensorAut : l.filteredTensorAut A →* l.gradedTensorAut A :=
  MonoidHom.codRestrict
    { toFun η := monoidalAutOfComponents R H A (l.gradedPartGL · η) (l.gradedPartGL_natural η)
        (l.gradedPartGL_tensor η)
      map_one' := scalarExtensionComponent_ext R H A _ _ fun M ↦ by
        rw [scalarExtensionComponent_monoidalAutOfComponents, map_one, Units.val_one,
          scalarExtensionComponent_one, Module.End.one_eq_id]
      map_mul' η θ := scalarExtensionComponent_ext R H A _ _ fun M ↦ by
        rw [scalarExtensionComponent_mul, scalarExtensionComponent_monoidalAutOfComponents,
          scalarExtensionComponent_monoidalAutOfComponents,
          scalarExtensionComponent_monoidalAutOfComponents, map_mul, Units.val_mul,
          Module.End.mul_eq_comp] }
    (l.gradedTensorAut A) fun η ↦ l.mem_gradedTensorAut.mpr fun M a ↦ by
      rw [← map_inv]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, scalarExtensionComponent_gradedPartGL]
      exact ⟨l.mapsTo_gradedPart _ a, l.mapsTo_gradedPart _ a⟩

/-- The associated graded of a filtered tensor automorphism `η` sends a vector `x` of weight `a` to
the component of `η x` of weight `a`. -/
theorem scalarExtensionComponent_filteredToGradedTensorAut_of_mem (η : l.filteredTensorAut A)
    (M : FGComoduleCat.{u, v, u} R H) {a : ℤ} {x : A ⊗[R] M}
    (hx : x ∈ (l.cocharacterWeightSpace M a).baseChange A) :
    scalarExtensionComponent R H A (l.filteredToGradedTensorAut A η) M x =
      (l.cocharacterWeightProj M a).baseChange A (scalarExtensionComponent R H A η M x) := by
  rw [← l.gradedPart_of_mem _ hx, ← scalarExtensionComponent_gradedPartGL]
  simp only [filteredToGradedTensorAut, MonoidHom.codRestrict_apply, MonoidHom.coe_mk,
    OneHom.coe_mk]

/-- On the filtration step at `a`, the projection to weight `a` intertwines a filtered tensor
automorphism with its associated graded. -/
theorem baseChange_cocharacterWeightProj_scalarExtensionComponent_of_mem_weightFiltration
    (η : l.filteredTensorAut A) (M : FGComoduleCat.{u, v, u} R H) {a : ℤ} {x : A ⊗[R] M}
    (hx : x ∈ (l.weightFiltration M a).baseChange A) :
    (l.cocharacterWeightProj M a).baseChange A (scalarExtensionComponent R H A η M x) =
      scalarExtensionComponent R H A (l.filteredToGradedTensorAut A η) M
        ((l.cocharacterWeightProj M a).baseChange A x) := by
  have h := l.baseChange_cocharacterWeightProj_mem a x
  rw [l.scalarExtensionComponent_filteredToGradedTensorAut_of_mem η M h, ← l.gradedPart_of_mem _ h,
    l.gradedPart_baseChange_cocharacterWeightProj
      (l.mapsTo_scalarExtensionComponent η M (a + 1)) hx]

/-- A tensor automorphism that preserves the grading is its own associated graded. -/
@[simp]
theorem filteredToGradedTensorAut_inclusion (ζ : l.gradedTensorAut A) :
    l.filteredToGradedTensorAut A
      (Subgroup.inclusion (l.gradedTensorAut_le_filteredTensorAut A) ζ) = ζ := by
  refine Subtype.ext <| scalarExtensionComponent_ext R H A _ _ fun M ↦
    l.linearMap_ext_of_baseChange_cocharacterWeightSpace fun a x hx ↦ ?_
  rw [l.scalarExtensionComponent_filteredToGradedTensorAut_of_mem _ M hx, Subgroup.coe_inclusion,
    l.baseChange_cocharacterWeightProj_of_mem ((l.mem_gradedTensorAut.mp ζ.property M a).1 hx)]

variable (A) in
/-- Every tensor automorphism that preserves the grading is the associated graded of a filtered
one. -/
theorem filteredToGradedTensorAut_surjective :
    Function.Surjective (l.filteredToGradedTensorAut A) :=
  Function.RightInverse.surjective l.filteredToGradedTensorAut_inclusion

end Semiring

section Ring

variable {A : Type u} [CommRing A] [Algebra R A]

/-- A filtered tensor automorphism and its associated graded induce the same map on every
consecutive quotient of the filtration. -/
theorem scalarExtensionComponent_sub_filteredToGradedTensorAut_mem_of_mem_weightFiltration
    (η : l.filteredTensorAut A) (M : FGComoduleCat.{u, v, u} R H) {a : ℤ} {x : A ⊗[R] M}
    (hx : x ∈ (l.weightFiltration M a).baseChange A) :
    scalarExtensionComponent R H A η M x -
        scalarExtensionComponent R H A (l.filteredToGradedTensorAut A η) M x ∈
      (l.weightFiltration M (a + 1)).baseChange A := by
  let ζ := Subgroup.inclusion (l.gradedTensorAut_le_filteredTensorAut A)
    (l.filteredToGradedTensorAut A η)
  have hζ : (ζ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) =
      l.filteredToGradedTensorAut A η := Subgroup.coe_inclusion _ _
  rw [← hζ, l.sub_mem_baseChange_weightFiltration_iff
      (l.mapsTo_scalarExtensionComponent η M a hx) (l.mapsTo_scalarExtensionComponent ζ M a hx),
    l.baseChange_cocharacterWeightProj_scalarExtensionComponent_of_mem_weightFiltration η M hx,
    l.baseChange_cocharacterWeightProj_scalarExtensionComponent_of_mem_weightFiltration ζ M hx,
    filteredToGradedTensorAut_inclusion]

variable (A) in
/-- The associated graded of a filtered tensor automorphism is trivial exactly when the automorphism
acts as the identity on the consecutive quotients of the filtration. -/
@[simp]
theorem ker_filteredToGradedTensorAut :
    (l.filteredToGradedTensorAut A).ker =
      (l.trivialOnGradedTensorAut A).subgroupOf (l.filteredTensorAut A) := by
  have key {η : l.filteredTensorAut A} (hη : l.filteredToGradedTensorAut A η = 1)
      (M : FGComoduleCat.{u, v, u} R H) (a : ℤ) {x : A ⊗[R] M}
      (hx : x ∈ (l.weightFiltration M a).baseChange A) :
      scalarExtensionComponent R H A η M x - x ∈ (l.weightFiltration M (a + 1)).baseChange A := by
    simpa only [hη, Subgroup.coe_one, scalarExtensionComponent_one, LinearMap.id_apply] using
      l.scalarExtensionComponent_sub_filteredToGradedTensorAut_mem_of_mem_weightFiltration η M hx
  ext η
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_trivialOnGradedTensorAut]
  refine ⟨fun h M a ↦ ⟨fun x hx ↦ key h M a hx, fun x hx ↦ ?_⟩, fun h ↦ ?_⟩
  · simpa only [Subgroup.coe_inv] using key (η := η⁻¹) (by rw [map_inv, h, inv_one]) M a hx
  · refine Subtype.ext <| scalarExtensionComponent_ext R H A _ _ fun M ↦
      l.linearMap_ext_of_baseChange_cocharacterWeightSpace fun a x hx ↦ ?_
    have hx' := Submodule.baseChange_mono A
      (l.cocharacterWeightSpace_le_weightFiltration M le_rfl) hx
    have hηx := (l.sub_mem_baseChange_weightFiltration_iff
      (l.mapsTo_scalarExtensionComponent η M a hx') hx').mp ((h M a).1 x hx')
    rw [l.scalarExtensionComponent_filteredToGradedTensorAut_of_mem _ M hx, hηx,
      l.baseChange_cocharacterWeightProj_of_mem hx, Subgroup.coe_one, scalarExtensionComponent_one,
      LinearMap.id_apply]

/-- A filtered tensor automorphism induces a given graded automorphism exactly when
their quotient acts trivially on the graded pieces. -/
theorem filteredToGradedTensorAut_eq_iff (η : l.filteredTensorAut A) (ζ : l.gradedTensorAut A) :
    l.filteredToGradedTensorAut A η = ζ ↔ η.val / ζ.val ∈ l.trivialOnGradedTensorAut A := by
  conv_lhs => rw [← l.filteredToGradedTensorAut_inclusion ζ, ← MonoidHom.div_mem_ker_iff]
  rw [ker_filteredToGradedTensorAut, Subgroup.mem_subgroupOf, Subgroup.coe_div,
    Subgroup.coe_inclusion]

/-- The associated graded of `η` is trivial exactly when `η` acts as the identity on the consecutive
quotients of the filtration. -/
@[simp]
theorem filteredToGradedTensorAut_eq_one_iff {η : l.filteredTensorAut A} :
    l.filteredToGradedTensorAut A η = 1 ↔
      (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) ∈
        l.trivialOnGradedTensorAut A := by
  rw [filteredToGradedTensorAut_eq_iff, Subgroup.coe_one, div_one]

variable (A) in
/-- **The graded quotient of the filtered tensor automorphisms.** The filtered tensor automorphisms,
modulo those that act as the identity on the consecutive quotients of the filtration, are the tensor
automorphisms that preserve the grading. The class of `η` goes to its associated graded. -/
noncomputable def filteredTensorAutQuotientEquiv :
    l.filteredTensorAut A ⧸ (l.trivialOnGradedTensorAut A).subgroupOf (l.filteredTensorAut A) ≃*
      l.gradedTensorAut A :=
  QuotientGroup.liftEquiv _ (l.filteredToGradedTensorAut_surjective A)
    (l.ker_filteredToGradedTensorAut A).symm

/-- The class of `η` goes to the associated graded of `η`. -/
@[simp]
theorem filteredTensorAutQuotientEquiv_mk (η : l.filteredTensorAut A) :
    l.filteredTensorAutQuotientEquiv A (QuotientGroup.mk η) = l.filteredToGradedTensorAut A η := by
  rw [filteredTensorAutQuotientEquiv, QuotientGroup.liftEquiv_mk]

/-- The inverse sends an automorphism of the grading to its class. -/
@[simp]
theorem filteredTensorAutQuotientEquiv_symm_apply (ζ : l.gradedTensorAut A) :
    (l.filteredTensorAutQuotientEquiv A).symm ζ = QuotientGroup.mk
      (Subgroup.inclusion (l.gradedTensorAut_le_filteredTensorAut A) ζ) := by
  rw [MulEquiv.symm_apply_eq, filteredTensorAutQuotientEquiv_mk,
    filteredToGradedTensorAut_inclusion]

end Ring

section Functor

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- For a cocharacter of a bialgebra over a commutative ring, the associated graded action
is natural in the commutative value algebra. -/
noncomputable def filteredToGradedTensorAutNatTrans :
    l.filteredTensorAutFunctor ⟶ l.gradedTensorAutFunctor where
  app A := GrpCat.ofHom (X := l.filteredTensorAut A) (Y := l.gradedTensorAut A)
    (l.filteredToGradedTensorAut A)
  naturality A B f := by
    refine GrpCat.ext fun (η : l.filteredTensorAut A) ↦ ?_
    let ζ := l.filteredToGradedTensorAut A η
    have h := (l.filteredToGradedTensorAut_eq_iff η ζ).mp rfl
    have h' := Subgroup.mem_comap.mp (l.trivialOnGradedTensorAut_le_comap f.hom h)
    rw [map_div] at h'
    let F := tensorAutMapValueHom R H A B f.hom
    let x : l.filteredTensorAut B :=
      ⟨F η, Subgroup.mem_comap.mp (l.filteredTensorAut_le_comap f.hom η.property)⟩
    let y : l.gradedTensorAut B :=
      ⟨F ζ, Subgroup.mem_comap.mp (l.gradedTensorAut_le_comap f.hom ζ.property)⟩
    -- Both functor maps restrict the same base change homomorphism.
    change l.filteredToGradedTensorAut B x = y
    exact (l.filteredToGradedTensorAut_eq_iff x y).mpr h'

/-- On each algebra the natural transformation takes the associated graded. -/
@[simp]
theorem filteredToGradedTensorAutNatTrans_app (A : CommAlgCat.{u} R) :
    l.filteredToGradedTensorAutNatTrans.app A = GrpCat.ofHom (l.filteredToGradedTensorAut A) :=
  (rfl)

end Functor

end BialgHom
