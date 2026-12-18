/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.End
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
import Mathlib.LinearAlgebra.Contraction
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.DoubleCommutant
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trace
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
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

The comodule endomorphisms of `M` form a ring `E`, acting on `M` by evaluation and on `M*` on
the right by precomposition, and the balancing relations are the relations of the balanced tensor
product `M* ⊗_E M`, the module `TauCeti.BalancedTensorProduct` over this ring
(`TauCeti.Comodule.balancedTensorRelations_eq_balancingSubmodule`). The matrix coefficient map
descends to it (`TauCeti.Comodule.balancedMatrixCoefficientTensor`), and for a finite-dimensional
completely reducible comodule over a field the descended map is an isomorphism onto the
coefficient space (`TauCeti.Comodule.balancedMatrixCoefficientEquiv`).

## Main declarations

* `TauCeti.Comodule.balancingSubmodule`: the relations `φ ⊗ f m - (φ ∘ f) ⊗ m` in `M* ⊗ M`, for
  comodule endomorphisms `f`.
* `TauCeti.Comodule.balancingSubmodule_eq_bot_of_forall_exists_eq_smul_id`: there are no balancing
  relations when every comodule endomorphism of `M` is a scalar.
* `TauCeti.Comodule.balancedTensorRelations_eq_balancingSubmodule`: the balancing relations are
  the relations of the tensor product of `M*` and `M` balanced over the ring of comodule
  endomorphisms of `M`.
* `TauCeti.Comodule.balancedMatrixCoefficientTensor`: the matrix coefficient map on that balanced
  tensor product.
* `TauCeti.Comodule.ker_matrixCoefficientTensor`: for a finite-dimensional completely reducible
  comodule over a field, the balancing relations span the kernel of the matrix coefficient map.
* `TauCeti.Comodule.matrixCoefficientTensor_eq_iff`: two tensors have the same matrix coefficient
  exactly when they differ by balancing relations.
* `TauCeti.Comodule.exists_comp_matrixCoefficientTensor_eq_iff`: the linear maps which factor
  through the matrix coefficient map are the balanced ones.
* `TauCeti.Comodule.balancedMatrixCoefficientEquiv`: for such a comodule, the balanced tensor
  product of `M*` and `M` is the coefficient space of `M`.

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

/-- A comodule all of whose endomorphisms are scalars has no balancing relations: the relation
`φ ⊗ f m - (φ ∘ f) ⊗ m` of the scalar endomorphism `f = c` is `φ ⊗ c m - c φ ⊗ m = 0`. -/
theorem balancingSubmodule_eq_bot_of_forall_exists_eq_smul_id
    (hM : ∀ f : Hom R C M M, ∃ c : R, f = c • Hom.id R C M) : balancingSubmodule R C M = ⊥ := by
  rw [eq_bot_iff, balancingSubmodule_le_iff]
  intro f φ m
  obtain ⟨c, rfl⟩ := hM f
  simp only [Hom.smul_apply, Hom.id_apply, Hom.smul_toLinearMap, Hom.id_toLinearMap,
    LinearMap.comp_smul, LinearMap.comp_id, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    sub_self, Submodule.zero_mem]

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

variable (R C M) in
/-- The balancing relations of a right comodule `M` are the relations defining the tensor
product of `M*` and `M` balanced over the ring of comodule endomorphisms of `M`, which acts on
`M` by evaluation and on `M*` by precomposition. -/
theorem balancedTensorRelations_eq_balancingSubmodule :
    balancedTensorRelations R (Hom R C M M) (Module.Dual R M) M = balancingSubmodule R C M := by
  refine le_antisymm ?_ (balancingSubmodule_le_iff.mpr fun f φ m ↦ ?_)
  · rw [balancedTensorRelations_def, Submodule.span_le]
    rintro _ ⟨f, φ, m, rfl⟩
    -- The two families of generators differ by a sign. The additive group structure of `M* ⊗ M`
    -- is given explicitly: unification does not find it.
    have h := @Submodule.neg_mem R (Module.Dual R M ⊗[R] M) _ TensorProduct.addCommGroup _
      (balancingSubmodule R C M) _ (tmul_sub_comp_tmul_mem_balancingSubmodule f φ m)
    rwa [@neg_sub _ TensorProduct.addCommGroup.toDivisionAddCommMonoid.toSubtractionMonoid] at h
  · rw [← BalancedTensorProduct.mkQ_eq_zero_iff, map_sub, BalancedTensorProduct.mkQ_tmul,
      BalancedTensorProduct.mkQ_tmul, sub_eq_zero, ← Hom.smul_def,
      ← BalancedTensorProduct.balance, Hom.op_smul_dual]

variable (R C M) in
/-- The matrix coefficient map on the tensor product `M* ⊗_E M` of `M*` and `M` balanced over the
ring `E` of comodule endomorphisms of `M`. It sends `φ ⊗ m` to the matrix coefficient
`(φ ⊗ id) ρ(m)`. -/
def balancedMatrixCoefficientTensor :
    BalancedTensorProduct R (Hom R C M M) (Module.Dual R M) M →ₗ[R] C :=
  BalancedTensorProduct.lift (matrixCoefficientBilinear (R := R) (C := C) (M := M))
    fun f φ m ↦ by
      rw [Hom.op_smul_dual, Hom.smul_def, matrixCoefficientBilinear_apply_apply,
        matrixCoefficientBilinear_apply_apply, matrixCoefficient_map]

/-- The balanced matrix coefficient map on a pure tensor is the matrix coefficient. -/
@[simp]
theorem balancedMatrixCoefficientTensor_tmul (φ : Module.Dual R M) (m : M) :
    balancedMatrixCoefficientTensor R C M (BalancedTensorProduct.tmul R (Hom R C M M) φ m) =
      matrixCoefficient (C := C) φ m :=
  BalancedTensorProduct.lift_tmul _ _ φ m

/-- The balanced matrix coefficient map on the image of a tensor of `M* ⊗ M` is its matrix
coefficient. -/
@[simp]
theorem balancedMatrixCoefficientTensor_mkQ (z : Module.Dual R M ⊗[R] M) :
    balancedMatrixCoefficientTensor R C M (BalancedTensorProduct.mkQ R (Hom R C M M) z) =
      matrixCoefficientTensor (C := C) z := by
  induction z using TensorProduct.inductionOn with
  | tmul φ m =>
    rw [BalancedTensorProduct.mkQ_tmul, balancedMatrixCoefficientTensor_tmul,
      matrixCoefficientTensor_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

variable (R C M) in
/-- The matrix coefficient map is the quotient map to the balanced tensor product followed by the
balanced matrix coefficient map. -/
@[simp]
theorem balancedMatrixCoefficientTensor_comp_mkQ :
    balancedMatrixCoefficientTensor R C M ∘ₗ BalancedTensorProduct.mkQ R (Hom R C M M) =
      matrixCoefficientTensor (R := R) (C := C) (M := M) :=
  LinearMap.ext balancedMatrixCoefficientTensor_mkQ

variable (R C M) in
/-- The range of the balanced matrix coefficient map is the coefficient space. -/
theorem range_balancedMatrixCoefficientTensor :
    LinearMap.range (balancedMatrixCoefficientTensor R C M) =
      matrixCoefficientSubmodule (R := R) (C := C) (M := M) := by
  rw [← range_matrixCoefficientTensor, ← balancedMatrixCoefficientTensor_comp_mkQ,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (BalancedTensorProduct.mkQ_surjective R (Hom R C M M)))]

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
  -- The source is named so that its additive group structure is found before unification.
  rw [LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule (M := Module.Dual k M ⊗[k] M),
    ker_matrixCoefficientTensor hM, balancingSubmodule_le_iff]
  simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- For a finite-dimensional completely reducible comodule over any field, the matrix coefficient
map is injective on the tensor product of `M*` and `M` balanced over the comodule endomorphisms
of `M`. -/
theorem balancedMatrixCoefficientTensor_injective (hM : IsCompletelyReducible k C M) :
    Function.Injective (balancedMatrixCoefficientTensor k C M) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := BalancedTensorProduct.mkQ_surjective k (Hom k C M M) x
  rwa [balancedMatrixCoefficientTensor_mkQ, ← LinearMap.mem_ker, ker_matrixCoefficientTensor hM,
    ← balancedTensorRelations_eq_balancingSubmodule, ← BalancedTensorProduct.mkQ_eq_zero_iff] at hx

/-- **The coefficient space of a completely reducible comodule is the balanced tensor product.**
For a finite-dimensional completely reducible comodule `M` over any field, for instance a simple
comodule, the matrix coefficient map identifies the tensor product `M* ⊗_E M` of `M*` and `M`
balanced over the ring `E` of comodule endomorphisms of `M` with the coefficient space of `M`. -/
noncomputable def balancedMatrixCoefficientEquiv (hM : IsCompletelyReducible k C M) :
    BalancedTensorProduct k (Hom k C M M) (Module.Dual k M) M ≃ₗ[k]
      matrixCoefficientSubmodule (R := k) (C := C) (M := M) :=
  LinearEquiv.ofInjective (balancedMatrixCoefficientTensor k C M)
      (balancedMatrixCoefficientTensor_injective hM) ≪≫ₗ
    LinearEquiv.ofEq _ _ (range_balancedMatrixCoefficientTensor k C M)

/-- The identification of the balanced tensor product with the coefficient space is the balanced
matrix coefficient map on underlying vectors. -/
@[simp]
theorem coe_balancedMatrixCoefficientEquiv (hM : IsCompletelyReducible k C M)
    (x : BalancedTensorProduct k (Hom k C M M) (Module.Dual k M) M) :
    (balancedMatrixCoefficientEquiv hM x : C) = balancedMatrixCoefficientTensor k C M x :=
  (rfl)

/-- The inverse identification sends the matrix coefficient of `φ` and `m` to `φ ⊗ m`. -/
@[simp]
theorem balancedMatrixCoefficientEquiv_symm_matrixCoefficient (hM : IsCompletelyReducible k C M)
    (φ : Module.Dual k M) (m : M) :
    (balancedMatrixCoefficientEquiv hM).symm
        ⟨matrixCoefficient (C := C) φ m, matrixCoefficient_mem_submodule φ m⟩ =
      BalancedTensorProduct.tmul k (Hom k C M M) φ m := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (by simp)

end Field

end TauCeti.Comodule
