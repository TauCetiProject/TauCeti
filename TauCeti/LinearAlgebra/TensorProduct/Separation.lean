/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.PruferDomain.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# Separating tensors by linear maps

Families of linear maps detecting zero in the left factor also detect zero after tensoring
with a projective right factor over a commutative semiring. Products of separating families
of linear functionals likewise detect zero tensors by contraction in both factors.
Over a Prüfer domain, for instance a principal ideal domain, tensoring with a torsion-free
right factor also preserves zero detection when the targets of the detecting maps are flat.
A family of linear functionals detecting zero in the right factor detects zero tensors by
contraction when the left factor is projective
(`TauCeti.tensor_eq_zero_of_forall_tensorComponent_eq_zero`), and detects the tensors lying in
the tensor product with a submodule of the left factor whose quotient is projective
(`Submodule.tensor_mem_range_iff_forall_tensorComponent_mem_of_forall_apply_eq_zero`). No
projectivity is required of the right factor, so the family may be much smaller than its dual.
These lemmas supply the shared separation step for rational-point separation and reducedness
of tensor products of algebras. Over a field, every module is projective. In particular, over a
commutative semiring without zero divisors, the tensor product of nonzero vectors of projective
modules is nonzero (`TauCeti.tmul_ne_zero`). Over a field, the line through such a tensor product
determines the lines through the two vectors (`TauCeti.span_singleton_tmul_eq_iff`).

The Prüfer-domain version adapts `New.tensor_eq_zero_of_separating` in
`src/Lib/General/LinearAlgebra/TensorChains.lean` of the community Riemann Hypothesis repository
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).

Contractions against a projective right factor also describe the kernel of a map of the left factor.
For a given tensor, finitely many contractions are enough, and they do not depend on the map.

## Main declarations

* `TensorProduct.exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero`: finitely many
  contractions of a tensor decide which maps of the left factor send it to zero.
* `TensorProduct.map_eq_zero_iff_forall_tensorComponent`: a map of the left factor sends a tensor
  to zero exactly when it sends each contraction to zero.
* `TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero`: a family of maps that detects zero in the left
  factor also detects zero in the tensor product.
* `TauCeti.tensor_eq_zero_of_forall_lid_map_eq_zero`: products of separating families of functionals
  detect zero tensors.
* `TauCeti.tmul_ne_zero`: the tensor product of nonzero vectors is nonzero.
* `TauCeti.tensor_eq_zero_of_forall_tensorComponent_eq_zero`: a family of functionals that detects
  zero in the right factor detects zero tensors when the left factor is projective.
* `TauCeti.span_singleton_tmul_eq_iff`: over a field, the line through a nonzero pure tensor
  determines the lines through its factors.
* `Submodule.tensor_mem_range_iff_forall_tensorComponent_mem_of_forall_apply_eq_zero`: a separating
  family of functionals decides which tensors lie in the tensor product with a submodule.
-/

public section

open scoped TensorProduct

namespace TensorProduct

universe u v w x

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If the right factor is projective, then finitely many contractions of a tensor `x` against
functionals on this factor decide which linear maps of the left factor send `x` to zero. -/
theorem exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero [Module.Projective R N]
    (x : M ⊗[R] N) :
    ∃ s : Finset (Module.Dual R N), ∀ {P : Type x} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P),
      (∀ φ ∈ s, f (_root_.LinearMap.tensorComponent φ x) = 0) →
        map f (LinearMap.id : N →ₗ[R] N) x = 0 := by
  classical
  obtain ⟨i, hi⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R N)
  let b := Finsupp.basisSingleOne (R := R) (ι := N)
  -- The coordinates of `x` in the free module that contains `N` have finite support.
  let c := equivFinsuppOfBasisRight b (map LinearMap.id i x)
  refine ⟨c.support.image fun n ↦ b.coord n ∘ₗ i, fun {P} _ _ f hf ↦ ?_⟩
  have h : map f i x = 0 := by
    apply (equivFinsuppOfBasisRight b (M := P)).injective
    ext n
    rw [map_zero, zero_apply, equivFinsuppOfBasisRight_apply_eq_tensorComponent,
      _root_.LinearMap.tensorComponent_map]
    by_cases hn : n ∈ c.support
    · exact hf _ (Finset.mem_image_of_mem _ hn)
    · have hc : c n = _root_.LinearMap.tensorComponent (b.coord n ∘ₗ i) x := by
        rw [equivFinsuppOfBasisRight_apply_eq_tensorComponent,
          _root_.LinearMap.tensorComponent_map, LinearMap.id_apply]
      rw [← hc, Finsupp.notMem_support_iff.mp hn, map_zero]
  have := congrArg (map LinearMap.id (Finsupp.linearCombination R id)) h
  simpa only [map_map, LinearMap.id_comp, hi, map_zero] using this

/-- If the right factor is projective, then a linear map of the left factor sends a tensor `x` to
zero exactly when it sends each contraction of `x` against a functional on the right factor to
zero. -/
theorem map_eq_zero_iff_forall_tensorComponent {P : Type x} [AddCommMonoid P] [Module R P]
    [Module.Projective R N] (f : M →ₗ[R] P) (x : M ⊗[R] N) :
    map f (LinearMap.id : N →ₗ[R] N) x = 0 ↔
      ∀ φ : Module.Dual R N, f (_root_.LinearMap.tensorComponent φ x) = 0 := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_⟩
  · have hφ := congrArg (_root_.LinearMap.tensorComponent φ) h
    rwa [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] at hφ
  · rw [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero]
    exact h φ

end TensorProduct

namespace TauCeti

/-- Tensoring a family of linear maps detecting zero with a projective module preserves
zero detection. The maps may take values in any modules, one for each index. -/
theorem tensor_eq_zero_of_forall_rTensor_eq_zero
    {R M N ι : Type*} {P : ι → Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (f : ∀ i, M →ₗ[R] P i) (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (x : M ⊗[R] N) (hx : ∀ i, (f i).rTensor N x = 0) :
    x = 0 := by
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  simp only [map_zero]
  apply hf
  intro i
  simpa only [← LinearMap.rTensor_def, hx i, map_zero, LinearMap.comp_id] using
    (LinearMap.tensorComponent_map φ (f i) LinearMap.id x).symm

/-- Contracting the right factor against a family of linear functionals detecting zero detects
zero tensors when the left factor is projective. The right factor need not be projective: the
family replaces the full dual of `TensorProduct.tensor_eq_of_forall_tensorComponent_eq`. -/
theorem tensor_eq_zero_of_forall_tensorComponent_eq_zero
    {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Projective R M]
    [AddCommMonoid N] [Module R N]
    (φ : ι → Module.Dual R N) (hφ : ∀ n, (∀ i, φ i n = 0) → n = 0)
    (x : M ⊗[R] N) (hx : ∀ i, LinearMap.tensorComponent (φ i) x = 0) :
    x = 0 := by
  rw [← (TensorProduct.comm R M N).map_eq_zero_iff]
  refine tensor_eq_zero_of_forall_rTensor_eq_zero φ hφ _ fun i ↦ ?_
  have h := hx i
  rw [LinearMap.tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff] at h
  rw [LinearMap.rTensor_comm, h, map_zero]

/-- Over a Prüfer domain, a family detecting zero in the left factor detects zero after tensoring
with a torsion-free module, when the targets of the detecting maps are flat. -/
theorem tensor_eq_zero_of_forall_rTensor_eq_zero_of_isTorsionFree
    {R M N ι : Type*} {P : ι → Type*} [CommRing R] [IsDomain R] [IsPruferDomain R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module.IsTorsionFree R N]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] [∀ i, Module.Flat R (P i)]
    (f : ∀ i, M →ₗ[R] P i)
    (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (x : M ⊗[R] N) (hx : ∀ i, (f i).rTensor N x = 0) :
    x = 0 := by
  obtain ⟨L, hL, hmem⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {x}
    (Set.finite_singleton x)
  let : Module.Finite R L := hL
  obtain ⟨y, rfl⟩ := hmem (Set.mem_singleton x)
  have hy (i : ι) : (f i).rTensor L y = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := P i) L.subtype L.subtype_injective
    rw [map_zero, LinearMap.lTensor_rTensor_comm]
    exact hx i
  rw [tensor_eq_zero_of_forall_rTensor_eq_zero f hf y hy, map_zero]

/-- Products of separating families of linear functionals detect zero tensors when the
right factor is projective. -/
theorem tensor_eq_zero_of_forall_lid_map_eq_zero
    {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N]
    (f : ι → M →ₗ[R] R) (g : κ → N →ₗ[R] R)
    (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (hg : ∀ n, (∀ j, g j n = 0) → n = 0)
    (x : M ⊗[R] N)
    (hx : ∀ i j, TensorProduct.lid R R (TensorProduct.map (f i) (g j) x) = 0) :
    x = 0 := by
  apply tensor_eq_zero_of_forall_rTensor_eq_zero f hf x
  intro i
  apply (TensorProduct.lid R N).injective
  simp only [map_zero]
  apply hg
  intro j
  have hcomp : (g j).comp ((TensorProduct.lid R N).toLinearMap.comp
      (TensorProduct.map (f i) LinearMap.id)) =
      (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map (f i) (g j)) := by
    ext m n
    simp
  exact (DFunLike.congr_fun hcomp x).trans (hx i j)

/-- Over a commutative semiring without zero divisors, for instance a field, the tensor product of
nonzero vectors of projective modules is nonzero: functionals not vanishing at the two vectors
contract their tensor product to a nonzero product of scalars. -/
theorem tmul_ne_zero {R M N : Type*} [CommSemiring R] [NoZeroDivisors R] [AddCommMonoid M]
    [Module R M] [Module.Projective R M] [AddCommMonoid N] [Module R N] [Module.Projective R N]
    {m : M} {n : N} (hm : m ≠ 0) (hn : n ≠ 0) : m ⊗ₜ[R] n ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero R hm
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero R hn
  intro h
  apply mul_ne_zero hf hg
  simpa using congrArg (TensorProduct.lid R R ∘ TensorProduct.map f g) h

/-- **A nonzero pure tensor determines the lines through its factors.** Over a field, if `v` and `w`
are nonzero, then `v' ⊗ w'` and `v ⊗ w` span the same line exactly when `v'` and `v` do and `w'`
and `w` do. -/
theorem span_singleton_tmul_eq_iff {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {v v' : V} {w w' : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    K ∙ (v' ⊗ₜ[K] w') = K ∙ (v ⊗ₜ[K] w) ↔ K ∙ v' = K ∙ v ∧ K ∙ w' = K ∙ w := by
  simp only [Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    -- Contract with a functional that is `1` on one of the two vectors.
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hw
    have h₁ : (z * g w') • v' = v := by
      simpa [hg, Units.smul_def, smul_smul] using
        congrArg ((TensorProduct.rid K V).toLinearMap ∘ₗ g.lTensor V) hz
    have h₂ : (z * f v') • w' = w := by
      simpa [hf, Units.smul_def, smul_smul] using
        congrArg ((TensorProduct.lid K W).toLinearMap ∘ₗ f.rTensor W) hz
    exact ⟨⟨Units.mk0 (z * g w') fun h ↦ hv (by simpa [h] using h₁.symm), h₁⟩,
      ⟨Units.mk0 (z * f v') fun h ↦ hw (by simpa [h] using h₂.symm), h₂⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a * b, (TensorProduct.smul_tmul_smul (a : K) (b : K) v' w').symm⟩

end TauCeti

namespace Submodule

/-- A tensor lies in the tensor product with a submodule whose quotient is projective exactly
when all its contractions against a family of linear functionals detecting zero in the right
factor lie in that submodule. The right factor need not be projective: the family replaces the
full dual of `Submodule.tensor_mem_range_iff_forall_tensorComponent_mem`. -/
theorem tensor_mem_range_iff_forall_tensorComponent_mem_of_forall_apply_eq_zero
    {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submodule R M) [Module.Projective R (M ⧸ S)]
    (φ : ι → Module.Dual R N) (hφ : ∀ n, (∀ i, φ i n = 0) → n = 0) (z : M ⊗[R] N) :
    z ∈ LinearMap.range (TensorProduct.map S.subtype (LinearMap.id : N →ₗ[R] N)) ↔
      ∀ i, LinearMap.tensorComponent (φ i) z ∈ S := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩ i
    rw [LinearMap.tensorComponent_map, subtype_apply]
    exact coe_mem _
  rw [← LinearMap.rTensor_def, ← rTensor_mkQ, LinearMap.mem_ker]
  refine TauCeti.tensor_eq_zero_of_forall_tensorComponent_eq_zero φ hφ _ fun i ↦ ?_
  rw [LinearMap.tensorComponent_rTensor, mkQ_apply, Quotient.mk_eq_zero]
  exact hz i

end Submodule
