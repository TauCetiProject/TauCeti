/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Faithfully flat descent for the functor of points

Let `A → B` be a faithfully flat extension of commutative `R`-algebras. The two maps
`B ⇉ B ⊗[A] B` give two restriction maps on the `B`-points represented by a Hopf algebra `H`.
This file proves that the `A`-points are exactly the `B`-points on which those restrictions agree,
as an equivalence of groups. The coordinate algebra need not be commutative for this algebraic
descent statement; the affine-group-scheme application specializes to commutative `H`.

The proof uses Mathlib's effective-descent theorem
`Algebra.IsEffective.of_faithfullyFlat`: the equalizer of
`B ⇉ B ⊗[A] B` is the image of `A`. A compatible point therefore factors through that
image, and `AlgEquiv.ofInjective` identifies the image with `A`. The resulting equivalence
respects convolution because its forward map is induced by postcomposition in the value algebra.

This is the affine, group-valued faithfully flat descent statement. The finite-presentation part of
an fppf cover is not needed for descent itself, so the result is stated at the natural faithfully
flat level.

## Main declarations

* `TauCeti.AlgHom.descentSubgroup`: the subgroup of `B`-points satisfying the
  equalizer condition over `B ⊗[A] B`.
* `TauCeti.AlgHom.mem_descentSubgroup_iff_mapValue_eq`: a `B`-point satisfies that condition exactly
  when its images under the two maps `B ⇉ B ⊗[A] B` are equal as points.
* `TauCeti.AlgHom.includeLeft_comp_toAlgHom_eq_includeRight_comp_toAlgHom`: the two maps
  `B ⇉ B ⊗[A] B` agree on `A`, as homomorphisms of `R`-algebras.
* `TauCeti.AlgHom.faithfullyFlatDescentMulEquiv`: `A`-points are equivalent to that descent
  subgroup.
* `TauCeti.AlgHom.exists_mapValue_eq_of_forall_comp_eq`: the existence part, for a faithfully flat
  homomorphism instead of an algebra.

## References

This is the affine representable case of faithfully flat descent. The algebraic input is
Mathlib's `Algebra.IsEffective.of_faithfullyFlat`, following the standard Amitsur equalizer
`A → B ⇉ B ⊗[A] B`.
-/

public section

open Algebra.TensorProduct WithConv
open scoped TensorProduct

namespace TauCeti

namespace AlgHom

universe u v w x

variable {R : Type u} {H : Type v} (A : Type w) (B : Type x)
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]

section Semiring

variable [CommSemiring A] [Semiring B] [Algebra R A] [Algebra R B] [Algebra A B]
variable [IsScalarTower R A B]

/-- The two maps `B ⇉ B ⊗[A] B` agree on `A`, as homomorphisms of `R`-algebras. -/
theorem includeLeft_comp_toAlgHom_eq_includeRight_comp_toAlgHom :
    ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars R).comp (IsScalarTower.toAlgHom R A B) =
      ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R).comp
        (IsScalarTower.toAlgHom R A B) :=
  _root_.AlgHom.ext fun a ↦ ((includeLeft : B →ₐ[A] B ⊗[A] B).commutes a).trans
    ((includeRight : B →ₐ[A] B ⊗[A] B).commutes a).symm

end Semiring

section CommSemiring

variable [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B] [Algebra A B]
variable [IsScalarTower R A B]

/-- The subgroup of `B`-points satisfying the descent equalizer condition along `A → B`.

A point `f : H →ₐ[R] B` belongs to this subgroup exactly when its two postcompositions
`H →ₐ[R] B ⇉ B ⊗[A] B` agree. The subgroup structure comes from functoriality of
convolution in the value algebra. -/
noncomputable def descentSubgroup :
    Subgroup (WithConv (H →ₐ[R] B)) :=
  MonoidHom.eqLocus
    (AlgHom.mapValue (H := H) ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars R))
    (AlgHom.mapValue (H := H) ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R))

/-- The descent equalizer condition as an equality of points: the images of `f` under the two maps
`B ⇉ B ⊗[A] B` are equal. -/
theorem mem_descentSubgroup_iff_mapValue_eq (f : WithConv (H →ₐ[R] B)) :
    f ∈ descentSubgroup (R := R) (H := H) A B ↔
      AlgHom.mapValue (H := H) ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars R) f =
        AlgHom.mapValue (H := H) ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R) f :=
  Iff.rfl

/-- Pointwise form of the descent equalizer condition. -/
@[simp]
theorem mem_descentSubgroup_iff_apply (f : WithConv (H →ₐ[R] B)) :
    f ∈ descentSubgroup (R := R) (H := H) A B ↔
      ∀ h, (includeLeft (R := A) (S := A) (A := B) (B := B)) (f h) =
        (includeRight (R := A) (A := B) (B := B)) (f h) := by
  rw [mem_descentSubgroup_iff_mapValue_eq]
  simp only [AlgHom.mapValue_apply, WithConv.toConv_injective.eq_iff, DFunLike.ext_iff,
    AlgHom.comp_apply, AlgHom.coe_restrictScalars']

private noncomputable def faithfullyFlatDescentHom :
    WithConv (H →ₐ[R] A) →* descentSubgroup (R := R) (H := H) A B :=
  (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B)).codRestrict _ fun f => by
    rw [mem_descentSubgroup_iff_apply]
    intro h
    simp

private theorem faithfullyFlatDescentHom_apply (f : WithConv (H →ₐ[R] A)) :
    (faithfullyFlatDescentHom (R := R) (H := H) A B f : WithConv (H →ₐ[R] B)) =
      AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B) f :=
  rfl

end CommSemiring

section CommRing

variable [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
variable [IsScalarTower R A B] [Module.FaithfullyFlat A B]

private theorem faithfullyFlatDescentHom_bijective :
    Function.Bijective (faithfullyFlatDescentHom (R := R) (H := H) A B) := by
  constructor
  · intro f g hfg
    apply AlgHom.mapValue_injective (φ := IsScalarTower.toAlgHom R A B)
      (FaithfulSMul.algebraMap_injective A B)
    simpa only [faithfullyFlatDescentHom_apply] using congr_arg Subtype.val hfg
  · intro f
    obtain ⟨g, hg⟩ := (AlgHom.mem_mrange_mapValue_iff (H := H)
      (φ := IsScalarTower.toAlgHom R A B) (FaithfulSMul.algebraMap_injective A B)).mpr fun h => by
        have hr : f.val.ofConv h ∈ Set.range (algebraMap A B) := by
          rw [← Algebra.IsEffective.eqLocus_includeLeft_includeRight
            (Algebra.IsEffective.of_faithfullyFlat A B)]
          exact (mem_descentSubgroup_iff_apply (R := R) A B f.val).mp f.property h
        obtain ⟨y, hy⟩ := hr
        exact (AlgHom.mem_range _).mpr ⟨y, by rw [IsScalarTower.coe_toAlgHom', hy]⟩
    exact ⟨g, Subtype.ext (by rw [faithfullyFlatDescentHom_apply, hg])⟩

/-- **Faithfully flat descent for affine group-valued points.** If `B` is faithfully flat over
`A`, base change identifies the convolution group of `A`-points of `H` with the subgroup of
`B`-points whose two restrictions to `B ⊗[A] B` agree. -/
noncomputable def faithfullyFlatDescentMulEquiv :
    WithConv (H →ₐ[R] A) ≃* descentSubgroup (R := R) (H := H) A B :=
  MulEquiv.ofBijective (faithfullyFlatDescentHom (R := R) (H := H) A B)
    (faithfullyFlatDescentHom_bijective (R := R) (H := H) A B)

/-- The faithfully flat descent equivalence sends an `A`-point to its base change to `B`. -/
@[simp]
theorem faithfullyFlatDescentMulEquiv_apply (f : WithConv (H →ₐ[R] A)) :
    (faithfullyFlatDescentMulEquiv (R := R) (H := H) A B f : WithConv (H →ₐ[R] B)) =
      AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B) f := by
  rw [faithfullyFlatDescentMulEquiv, MulEquiv.ofBijective_apply]
  exact faithfullyFlatDescentHom_apply (R := R) A B f

/-- Descending a compatible `B`-point and extending it back to `B` recovers the original
point. -/
@[simp]
theorem mapValue_faithfullyFlatDescentMulEquiv_symm_apply
    (f : descentSubgroup (R := R) (H := H) A B) :
    WithConv.toConv ((IsScalarTower.toAlgHom R A B).comp
      ((faithfullyFlatDescentMulEquiv (R := R) (H := H) A B).symm f).ofConv) = f.val := by
  rw [← AlgHom.mapValue_apply, ← faithfullyFlatDescentMulEquiv_apply]
  exact congr_arg Subtype.val
    ((faithfullyFlatDescentMulEquiv (R := R) (H := H) A B).apply_symm_apply f)

/-- **Descent of a point along a faithfully flat homomorphism.** Let `i : A → B` be a faithfully
flat homomorphism of `R`-algebras. A `B`-point `f` comes from an `A`-point if any two homomorphisms
out of `B` that agree on `A` have the same effect on `f`. The two inclusions of `B` in `B ⊗[A] B`
suffice, but in this form no structure of `A`-algebra on `B` has to be chosen. -/
theorem exists_mapValue_eq_of_forall_comp_eq {A : Type w} {B : Type x} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {i : A →ₐ[R] B} (hi : i.toRingHom.FaithfullyFlat)
    {f : WithConv (H →ₐ[R] B)}
    (hf : ∀ (C : Type x) [CommRing C] [Algebra R C] (l r : B →ₐ[R] C), l.comp i = r.comp i →
      AlgHom.mapValue l f = AlgHom.mapValue r f) :
    ∃ g : WithConv (H →ₐ[R] A), AlgHom.mapValue i g = f := by
  let _ : Algebra A B := i.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (i.commutes r).symm
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.mp hi
  -- The structure of `A`-algebra on `B` is chosen such that its structure map is `i`.
  have hi' : IsScalarTower.toAlgHom R A B = i := AlgHom.ext fun _ ↦ rfl
  have hfd : f ∈ descentSubgroup (R := R) (H := H) A B :=
    (mem_descentSubgroup_iff_mapValue_eq A B f).mpr <| hf _ _ _ <| by
      rw [← hi', includeLeft_comp_toAlgHom_eq_includeRight_comp_toAlgHom]
  refine ⟨(faithfullyFlatDescentMulEquiv A B).symm ⟨f, hfd⟩, ?_⟩
  rw [← hi', AlgHom.mapValue_apply, mapValue_faithfullyFlatDescentMulEquiv_symm_apply]

end CommRing

end AlgHom

end TauCeti
