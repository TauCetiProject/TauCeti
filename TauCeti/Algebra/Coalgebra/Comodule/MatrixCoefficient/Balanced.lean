/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Contraction
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trace
import TauCeti.Algebra.Coalgebra.Subcomodule.Convolution
import TauCeti.LinearAlgebra.Trace.Centralizer

/-!
# The relations among the matrix coefficients of a completely reducible comodule

Let `M` be a right comodule over a coalgebra `C`. The matrix coefficient map `M* ⊗ M → C`,
`φ ⊗ m ↦ (φ ⊗ id) ρ(m)`, has the coefficient space of `M` as its range. Every comodule
endomorphism `f` of `M` gives relations: the tensors `φ ⊗ f m` and `(φ ∘ f) ⊗ m` have the same
matrix coefficient. Their differences span the submodule `TauCeti.Comodule.balancingSubmodule` of
balancing relations; the quotient of `M* ⊗ M` by it is the tensor product of `M*` and `M`
balanced over the endomorphism ring `E` of `M`, that is, the coequalizer of the two maps
`M* ⊗ E ⊗ M ⇉ M* ⊗ M`.

For a finite-dimensional completely reducible comodule over any field, for instance a simple
comodule, these are the only relations (`TauCeti.Comodule.ker_matrixCoefficientTensor`). So the
matrix coefficient map presents the coefficient space of `M` as that balanced tensor product: a
linear map out of `M* ⊗ M` factors through the matrix coefficient map exactly when it is balanced
(`TauCeti.Comodule.exists_comp_matrixCoefficientTensor_eq_iff`). No hypothesis on the
endomorphism ring is made; for a simple comodule over a field which is not algebraically closed
it can be a proper division algebra over the field, as for the norm-one torus of `ℂ` over `ℝ`
acting on `ℝ²` by rotations. Over an algebraically closed field the endomorphisms of a simple
comodule are scalars and there are no relations
(`TauCeti.Comodule.matrixCoefficientTensor_injective`).

The trace pairing detects the kernel of the coefficient map: a tensor is in the kernel exactly
when the corresponding endomorphism of `M` is trace-orthogonal to the image of the convolution
dual. By the double commutant theorem `TauCeti.Comodule.range_convolutionAction_eq_centralizer`
that image is the commutant of the comodule endomorphisms, whose trace-orthogonal complement
consists of the sums of commutators with comodule endomorphisms
(`LinearMap.mem_span_mul_sub_mul_iff_forall_trace_mul_eq_zero`). Complete reducibility is used
only for the double commutant theorem, and cannot be dropped: the standard two-dimensional
representation of the group of invertible upper triangular matrices has only scalar
endomorphisms, hence no balancing relations, but its coefficient space has dimension three.

The balanced tensor product is described here by its relations and its universal property, not
as a quotient module.

## Main declarations

* `TauCeti.Comodule.balancingSubmodule`: the relations `φ ⊗ f m - (φ ∘ f) ⊗ m` in `M* ⊗ M`, for
  comodule endomorphisms `f`.
* `TauCeti.Comodule.ker_matrixCoefficientTensor`: for a finite-dimensional completely reducible
  comodule over a field, they span the kernel of the matrix coefficient map.
* `TauCeti.Comodule.matrixCoefficientTensor_eq_iff`: two tensors have the same matrix coefficient
  exactly when they differ by balancing relations.
* `TauCeti.Comodule.exists_comp_matrixCoefficientTensor_eq_iff`: the linear maps which factor
  through the matrix coefficient map are the balanced ones.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), §12, matrix coefficients.
* N. Jacobson, *Basic Algebra II*, 2nd ed., §4.3, the density theorem.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section CommRing

variable (R C M : Type*) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- The balancing relations of a right comodule `M`: the submodule of `M* ⊗ M` spanned by the
differences `φ ⊗ f m - (φ ∘ f) ⊗ m`, for comodule endomorphisms `f` of `M`. The quotient of
`M* ⊗ M` by it is the tensor product of `M*` and `M` balanced over the endomorphism ring of
`M`. -/
def balancingSubmodule : Submodule R (Module.Dual R M ⊗[R] M) :=
  Submodule.span R (Set.range fun x : Hom R C M M × Module.Dual R M × M ↦
    x.2.1 ⊗ₜ[R] x.1 x.2.2 - (x.2.1 ∘ₗ x.1.toLinearMap) ⊗ₜ[R] x.2.2)

variable {R C M}

/-- The generators of the balancing relations. -/
theorem tmul_sub_comp_tmul_mem_balancingSubmodule (f : Hom R C M M) (φ : Module.Dual R M)
    (m : M) : φ ⊗ₜ[R] f m - (φ ∘ₗ f.toLinearMap) ⊗ₜ[R] m ∈ balancingSubmodule R C M :=
  Submodule.subset_span ⟨(f, φ, m), rfl⟩

/-- A submodule contains the balancing relations exactly when it contains their generators. -/
theorem balancingSubmodule_le_iff {N : Submodule R (Module.Dual R M ⊗[R] M)} :
    balancingSubmodule R C M ≤ N ↔ ∀ (f : Hom R C M M) (φ : Module.Dual R M) (m : M),
      φ ⊗ₜ[R] f m - (φ ∘ₗ f.toLinearMap) ⊗ₜ[R] m ∈ N := by
  rw [balancingSubmodule, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h f φ m ↦ h (f, φ, m), fun h x ↦ h x.1 x.2.1 x.2.2⟩

variable (R C M) in
/-- The matrix coefficient map kills the balancing relations: pushing the vector forward along a
comodule endomorphism is the same as pulling the functional back. -/
theorem balancingSubmodule_le_ker_matrixCoefficientTensor :
    balancingSubmodule R C M ≤
      LinearMap.ker (matrixCoefficientTensor (R := R) (C := C) (M := M)) := by
  rw [balancingSubmodule_le_iff]
  intro f φ m
  rw [LinearMap.mem_ker, map_sub, matrixCoefficientTensor_tmul, matrixCoefficientTensor_tmul,
    matrixCoefficient_map, sub_self]

/-- Under `M* ⊗ M → End M`, the balancing relations contain every commutator of a comodule
endomorphism with a linear endomorphism. -/
private theorem span_commutator_le_map_balancingSubmodule [Module.Free R M] [Module.Finite R M] :
    Submodule.span R (Set.image2 (fun d g ↦ d * g - g * d)
        (Set.range fun f : Hom R C M M ↦ f.toLinearMap) Set.univ) ≤
      (balancingSubmodule R C M).map (dualTensorHom R M M) := by
  have key (f : Hom R C M M) (y : Module.Dual R M ⊗[R] M) :
      f.toLinearMap * dualTensorHom R M M y - dualTensorHom R M M y * f.toLinearMap ∈
        (balancingSubmodule R C M).map (dualTensorHom R M M) := by
    induction y with
    | tmul φ m =>
      refine ⟨_, tmul_sub_comp_tmul_mem_balancingSubmodule f φ m, LinearMap.ext fun x ↦ ?_⟩
      simp [dualTensorHom_apply]
    | add y z hy hz =>
      rw [map_add, mul_add, add_mul, add_sub_add_comm]
      exact add_mem hy hz
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨f, rfl⟩, g, -, rfl⟩
  obtain ⟨y, rfl⟩ := (dualTensorHom_bijective (R := R) (M := M) (N := M)).2 g
  exact key f y

end CommRing

section Field

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M] [Module.Finite k M]

/-- **The relations among the matrix coefficients of a completely reducible comodule.** Over any
field, the kernel of the matrix coefficient map `M* ⊗ M → C` of a finite-dimensional completely
reducible comodule `M`, for instance a simple comodule, is spanned by the balancing relations
`φ ⊗ f m - (φ ∘ f) ⊗ m`, for comodule endomorphisms `f` of `M`. Equivalently, the matrix
coefficient map onto the coefficient space of `M` is the coequalizer of the two maps
`M* ⊗ E ⊗ M ⇉ M* ⊗ M` given by the actions of the endomorphism ring `E` of `M`. -/
theorem ker_matrixCoefficientTensor (hM : IsCompletelyReducible k C M) :
    LinearMap.ker (matrixCoefficientTensor (R := k) (C := C) (M := M)) =
      balancingSubmodule k C M := by
  refine le_antisymm (fun z hz ↦ ?_) (balancingSubmodule_le_ker_matrixCoefficientTensor k C M)
  have hmem : dualTensorHom k M M z ∈ (balancingSubmodule k C M).map (dualTensorHom k M M) := by
    apply span_commutator_le_map_balancingSubmodule
    rw [LinearMap.mem_span_mul_sub_mul_iff_forall_trace_mul_eq_zero,
      ← range_convolutionAction_eq_centralizer hM]
    rintro _ ⟨a, rfl⟩
    rw [← WithConv.apply_matrixCoefficientTensor_eq_trace, LinearMap.mem_ker.mp hz, map_zero]
  obtain ⟨y, hy, hyz⟩ := hmem
  rwa [← (dualTensorHom_bijective (R := k) (M := M) (N := M)).1 hyz]

/-- Two tensors in `M* ⊗ M` have the same matrix coefficient, for a finite-dimensional completely
reducible comodule `M` over any field, exactly when they differ by balancing relations. -/
theorem matrixCoefficientTensor_eq_iff (hM : IsCompletelyReducible k C M)
    {y z : Module.Dual k M ⊗[k] M} :
    matrixCoefficientTensor (C := C) y = matrixCoefficientTensor (C := C) z ↔
      y - z ∈ balancingSubmodule k C M := by
  rw [← ker_matrixCoefficientTensor hM, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- **The coefficient space of a completely reducible comodule is the balanced tensor product.**
For a finite-dimensional completely reducible comodule `M` over any field, a linear map `g` out
of `M* ⊗ M` factors through the matrix coefficient map exactly when it is balanced over the
comodule endomorphisms of `M`, that is, `g (φ ⊗ f m) = g ((φ ∘ f) ⊗ m)` for every comodule
endomorphism `f`. The factorization is determined on the coefficient space of `M`, the range of
the matrix coefficient map. -/
theorem exists_comp_matrixCoefficientTensor_eq_iff (hM : IsCompletelyReducible k C M)
    {N : Type*} [AddCommGroup N] [Module k N] {g : Module.Dual k M ⊗[k] M →ₗ[k] N} :
    (∃ g' : C →ₗ[k] N, g' ∘ₗ matrixCoefficientTensor (C := C) = g) ↔
      ∀ (f : Hom k C M M) (φ : Module.Dual k M) (m : M),
        g (φ ⊗ₜ[k] f m) = g ((φ ∘ₗ f.toLinearMap) ⊗ₜ[k] m) := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨g', rfl⟩ f φ m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, matrixCoefficientTensor_tmul,
      matrixCoefficientTensor_tmul, matrixCoefficient_map]
  · have hker : LinearMap.ker (matrixCoefficientTensor (R := k) (C := C) (M := M)) ≤
        LinearMap.ker g := by
      rw [ker_matrixCoefficientTensor hM, balancingSubmodule_le_iff]
      intro f φ m
      rw [LinearMap.mem_ker, map_sub, hg, sub_self]
    obtain ⟨s, hs⟩ := (matrixCoefficientTensor (R := k) (C := C)
      (M := M)).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    obtain ⟨g', hg'⟩ := LinearMap.exists_extend (g ∘ₗ s)
    refine ⟨g', LinearMap.ext fun z ↦ ?_⟩
    have hz := LinearMap.congr_fun hg' ((matrixCoefficientTensor (C := C)).rangeRestrict z)
    have hsz := congrArg Subtype.val
      (LinearMap.congr_fun hs ((matrixCoefficientTensor (C := C)).rangeRestrict z))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.codRestrict_apply] at hz
    rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.id_apply,
      LinearMap.codRestrict_apply] at hsz
    rw [LinearMap.comp_apply, hz, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
    refine hker ?_
    rw [LinearMap.mem_ker, map_sub, hsz, sub_self]

end Field

end TauCeti.Comodule
