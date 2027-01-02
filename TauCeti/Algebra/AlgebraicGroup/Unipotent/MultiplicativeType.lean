/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.FieldExtension
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected

/-!
# Homomorphisms between unipotent groups and groups of multiplicative type are trivial

Let `k` be a field, let `H` be the coordinate Hopf algebra of a unipotent affine group `U` over
`k`, in the comodule sense `TauCeti.unipotentCommHopfAlgProperty`, and let `D` be a finite-type
affine group of multiplicative type over `k`, in the sense
`TauCeti.multiplicativeTypeCommHopfAlgProperty`: its coordinate Hopf algebra is spanned by
group-like elements after extension of scalars to an algebraic closure `K` of `k`. The group `D`
need not be diagonalizable over `k`; a nonsplit torus is an example.

Unipotence is preserved by extension of the base field
(`TauCeti.unipotentCommHopfAlgProperty.baseChange`), so over `K` the two groups are a unipotent
group and a diagonalizable group, between which every homomorphism is trivial in both directions
(`TauCeti.unipotentCommHopfAlgProperty.apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top` and
`TauCeti.unipotentCommHopfAlgProperty.bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top`).
A coordinate morphism over `k` is determined by its extension to `K`, since `k → K` is injective
and coordinate algebras over a field are flat. Hence:

* every homomorphism `U → D` is trivial (Milne, Corollary 14.18);
* every homomorphism `D → U` is trivial;
* a group that is both unipotent and of multiplicative type is trivial, by the first statement
  for its identity homomorphism.

A homomorphism of affine groups is a morphism of coordinate bialgebras in the opposite direction,
and it is trivial when that morphism is the counit followed by the unit. The first two statements
are proved for morphisms of coalgebras, which in the second must send `1` to `1`, with the
bialgebra forms as corollaries. No smoothness or finiteness is assumed of the unipotent group, so
they apply to `αₚ`, and to `μₚ` as a group of multiplicative type.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.apply_eq_algebraMap_counit_of_multiplicativeType` and
  `TauCeti.multiplicativeTypeCommHopfAlgProperty.bialgHom_eq_unit_comp_counit_of_unipotent`:
  homomorphisms from a unipotent group to a group of multiplicative type are trivial.
* `TauCeti.unipotentCommHopfAlgProperty.apply_eq_algebraMap_counit_of_map_one_of_multiplicativeType`
  and `TauCeti.unipotentCommHopfAlgProperty.bialgHom_eq_unit_comp_counit_of_multiplicativeType`:
  homomorphisms from a group of multiplicative type to a unipotent group are trivial.
* `TauCeti.multiplicativeTypeCommHopfAlgProperty.algebraMap_bijective_of_unipotent`: a unipotent
  group of multiplicative type is trivial.
* `TauCeti.FiniteTypeCommHopfAlgCat.sup_eq_augmentation_of_multiplicativeType_of_unipotent`: a
  closed subgroup of multiplicative type meets a unipotent closed subgroup trivially.
* `TauCeti.FiniteTypeCommHopfAlgCat.comp_mkQuotient_surjective_of_multiplicativeType_of_unipotent`:
  a closed subgroup of multiplicative type maps by a closed immersion along a homomorphism with
  unipotent kernel.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14, in particular Corollary 14.18, p. 284.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {D : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
  (hD : multiplicativeTypeCommHopfAlgProperty k D)
include hH hD

/-- **Every homomorphism from a unipotent group to a group of multiplicative type is trivial**
(Milne, Corollary 14.18). If `H` is unipotent and `D` is of multiplicative type, then every
coalgebra morphism `f : D → H`, in particular every bialgebra morphism, is
`algebraMap k H ∘ counit`. -/
theorem apply_eq_algebraMap_counit_of_multiplicativeType {F : Type*} [FunLike F D H]
    [CoalgHomClass F k D H] (f : F) (a : D) : f a = algebraMap k H (Coalgebra.counit a) := by
  -- Over an algebraic closure `K`, the extension of `f` is a coalgebra morphism from a
  -- group-like-spanned coalgebra to a unipotent Hopf algebra.
  let K := AlgebraicClosure k
  let fK : K ⊗[k] D →ₗc[K] K ⊗[k] H :=
    Coalgebra.TensorProduct.map (CoalgHom.id K K) (CoalgHom.ofClass f)
  have h := (hH.baseChange (K := K)).apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff K _).mp
      ((multiplicativeTypeCommHopfAlgProperty_iff k D).mp hD)) fK (1 ⊗ₜ[k] a)
  -- Both sides of `h` are pure tensors `1 ⊗ₜ _`, and `x ↦ 1 ⊗ₜ x` is injective over a field.
  apply Algebra.TensorProduct.includeRight_injective (R := k) (A := K) (algebraMap k K).injective
  simpa [fK, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def] using h

/-- **Every homomorphism from a group of multiplicative type to a unipotent group is trivial**,
on coalgebras. If `H` is unipotent and `D` is of multiplicative type, then every coalgebra
morphism `f : H → D` with `f 1 = 1` is `algebraMap k D ∘ counit`. -/
theorem apply_eq_algebraMap_counit_of_map_one_of_multiplicativeType (f : H →ₗc[k] D)
    (h1 : f 1 = 1) (c : H) : f c = algebraMap k D (Coalgebra.counit c) := by
  -- Over an algebraic closure `K`, the extension of `f` is a coalgebra morphism from a unipotent
  -- Hopf algebra to a group-like-spanned bialgebra, and it sends `1` to `1`.
  let K := AlgebraicClosure k
  let fK : K ⊗[k] H →ₗc[K] K ⊗[k] D := Coalgebra.TensorProduct.map (CoalgHom.id K K) f
  have hfK : fK 1 = 1 := by
    simp [fK, Algebra.TensorProduct.one_def (A := K) (B := H), h1,
      Algebra.TensorProduct.one_def (A := K) (B := D)]
  have h :=
    (hH.baseChange (K := K)).apply_eq_algebraMap_counit_of_map_one_of_groupLikeSetSpan_eq_top
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff K _).mp
        ((multiplicativeTypeCommHopfAlgProperty_iff k D).mp hD)) fK hfK (1 ⊗ₜ[k] c)
  -- Both sides of `h` are pure tensors `1 ⊗ₜ _`, and `x ↦ 1 ⊗ₜ x` is injective over a field.
  apply Algebra.TensorProduct.includeRight_injective (R := k) (A := K) (algebraMap k K).injective
  simpa [fK, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def] using h

/-- **Every homomorphism from a group of multiplicative type to a unipotent group is trivial.**
If `H` is unipotent and `D` is of multiplicative type, then every bialgebra morphism `H → D` is
the counit followed by the unit. -/
theorem bialgHom_eq_unit_comp_counit_of_multiplicativeType (φ : H →ₐc[k] D) :
    φ = (Bialgebra.unitBialgHom k D).comp (Bialgebra.counitBialgHom k H) :=
  BialgHom.ext fun c ↦
    hH.apply_eq_algebraMap_counit_of_map_one_of_multiplicativeType hD φ.toCoalgHom (map_one φ) c

end unipotentCommHopfAlgProperty

namespace multiplicativeTypeCommHopfAlgProperty

variable (hD : multiplicativeTypeCommHopfAlgProperty k D)
include hD

/-- **Every homomorphism from a unipotent group to a group of multiplicative type is trivial**
(Milne, Corollary 14.18). If `D` is of multiplicative type and `H` is unipotent, then every
bialgebra morphism `D → H` is the counit followed by the unit. -/
theorem bialgHom_eq_unit_comp_counit_of_unipotent
    (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H)) (f : D →ₐc[k] H) :
    f = (Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k D) :=
  BialgHom.ext fun a ↦ hH.apply_eq_algebraMap_counit_of_multiplicativeType hD f a

/-- **A group that is both unipotent and of multiplicative type is trivial**: its coordinate
Hopf algebra is the base field. -/
theorem algebraMap_bijective_of_unipotent (hU : unipotentCommHopfAlgProperty k D.obj) :
    Function.Bijective (algebraMap k D) :=
  ⟨Bialgebra.algebraMap_injective D, fun a ↦ ⟨Coalgebra.counit a,
    (hU.apply_eq_algebraMap_counit_of_multiplicativeType hD (CoalgHom.id k D) a).symm⟩⟩

end multiplicativeTypeCommHopfAlgProperty

/-- **A closed subgroup of multiplicative type meets a unipotent closed subgroup trivially**, over
any field and scheme-theoretically: the Hopf ideals `I` and `U` of the two subgroups generate the
augmentation ideal. Neither subgroup has to be smooth. -/
theorem FiniteTypeCommHopfAlgCat.sup_eq_augmentation_of_multiplicativeType_of_unipotent
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I U : HopfIdeal k G}
    (hI : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I))
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj U)) :
    I ⊔ U = HopfIdeal.augmentation k G := by
  -- The restriction of functions from `I` to the intersection, a unipotent group, is trivial.
  have h := hI.bialgHom_eq_unit_comp_counit_of_unipotent
    (hU.of_surjective (CommHopfAlgCat.quotientMapOfLe G.obj (le_sup_right : U ≤ I ⊔ U)).hom
      (CommHopfAlgCat.quotientMapOfLe_surjective _ _))
    (CommHopfAlgCat.quotientMapOfLe G.obj (le_sup_left : I ≤ I ⊔ U)).hom
  refine le_antisymm (HopfIdeal.le_augmentation k G _) fun x hx ↦ ?_
  have hx' := congr($h (CommHopfAlgCat.mkQuotient G.obj I |>.hom x))
  rw [← CommHopfAlgCat.comp_apply, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe] at hx'
  refine (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mp (hx'.trans ?_)
  rw [BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, CoalgHomClass.counit_comp_apply,
    (HopfIdeal.mem_augmentation k G).mp hx, map_zero]

/-- **A closed subgroup of multiplicative type maps by a closed immersion along a homomorphism with
unipotent kernel**, over any field. Let `π : O(Q) ⟶ O(G)` represent a homomorphism `G → Q` with
unipotent kernel, and let `J` cut out a closed subgroup `D` of `G` of multiplicative type. Then the
coordinate map of the composite `D → G → Q` is surjective. -/
theorem FiniteTypeCommHopfAlgCat.comp_mkQuotient_surjective_of_multiplicativeType_of_unipotent
    {G Q : FiniteTypeCommHopfAlgCat.{u, u} k} (π : Q.obj ⟶ G.obj)
    (hπ : unipotentCommHopfAlgProperty k
      (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.kernelHopfIdeal π)))
    {J : HopfIdeal k G}
    (hJ : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G J)) :
    Function.Surjective (π ≫ CommHopfAlgCat.mkQuotient G.obj J).hom :=
  (π ≫ CommHopfAlgCat.mkQuotient G.obj J).surjective_of_kernelHopfIdeal_eq_augmentation
    ((CommHopfAlgCat.kernelHopfIdeal_comp_mkQuotient_eq_augmentation_iff π J).mpr
      (sup_eq_augmentation_of_multiplicativeType_of_unipotent hJ hπ))

end TauCeti
