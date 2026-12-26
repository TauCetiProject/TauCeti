/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor-product basis coordinates

This file records how contractions against one factor of a tensor product detect equality when
that factor is projective, how contracting against a basis of one factor extracts coefficients,
and how coordinates in a basis of one factor commute with maps of the other.
It also proves that the coordinates in bases obtained by scalar extension commute with a map of
the scalar-extension algebras, and that over a basis with at most one index a scalar extension
consists of pure tensors.

## Main declarations

* `TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent`: the coordinates in a basis of
  the right factor are contractions against its coordinate functionals.
* `TensorProduct.tensor_eq_of_forall_tensorComponent_eq`: contractions against a projective right
  factor detect equality.
* `TensorProduct.exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero`: finitely many
  contractions of a tensor decide which maps of the left factor send it to zero.
* `TensorProduct.map_eq_zero_iff_forall_tensorComponent`: a map of the left factor sends a tensor
  to zero exactly when it sends each contraction to zero.
* `TensorProduct.tensor_eq_of_forall_dualDistrib_eq`: pure duals of two projective factors
  detect equality of tensors with values in any module.
* `Submodule.tensor_mem_range_iff_forall_tensorComponent_mem`: contractions against a projective
  right factor detect membership in the tensor product with a submodule of the left factor.
* `Module.Basis.coord_tensorProduct`: the coordinate functionals of a tensor product basis are the
  images of the tensor products of the coordinate functionals under `TensorProduct.dualDistrib`.
* `Module.Basis.dualBasis_tensorProduct_apply`: the dual basis of a tensor product basis is the
  image of the tensor products of the dual bases under `TensorProduct.dualDistrib`.
* `Module.Basis.tensorComponent_coord_sum_tmul`: contracting against a coordinate functional of a
  basis of the right factor recovers the corresponding coefficient.
* `Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply` and
  `Module.Basis.lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft`: coordinates in a basis of
  the left factor commute with maps of the right factor, so such a map kills an element exactly
  when it kills every coordinate.
* `Module.Basis.mem_range_lTensor_subtype_iff`: an element of `M ⊗ N` lies in `M ⊗ W` exactly
  when its coordinates in a basis of `M` lie in `W`.
* `Module.Basis.mem_span_rTensor_of_forall_rTensor_coord_mem`: for a basis of `B` over `A`, an
  element of `B ⊗[R] M` whose coordinates in `A ⊗[R] M` lie in a submodule `W` lies in the span of
  the image of `W`.
* `TauCeti.exists_basis_forall_eq_one_tmul`: a scalar extension to a division ring has a basis
  of elements `1 ⊗ m`.
* `TensorProduct.forall_lTensor_eq_zero_iff_mem_range`: for projective `M`, the common kernel of
  the maps `1 ⊗ f_j` is `M ⊗ ⋂ ker f_j`.
* `Module.Basis.baseChange_reindex`: scalar extension of a basis commutes with reindexing it.
* `Module.Basis.baseChange_prod`: scalar extension of a product basis is transported to
  the product of the scalar-extended bases by `TensorProduct.prodRight`.
* `Module.Basis.baseChange_tensorProduct`: scalar extension of a tensor product basis is
  transported to the tensor product of the scalar-extended bases.
* `Module.Basis.baseChange_repr_tmul_basis`, `Module.Basis.baseChange_repr_tmul_eq_smul_mapRange`,
  `Module.Basis.baseChange_repr_one_tmul`, `Module.Basis.baseChange_equivFun_one_tmul`,
  `Module.Basis.baseChange_equivFun_symm_algebraMap`, and
  `Module.Basis.baseChange_repr_symm_single`: coordinates of pure tensors and single-coordinate
  inverses in a base-changed basis.
* `Module.Basis.mem_range_rTensor_iff`: a tensor of `S ⊗[R] M` lies in the image of `N ⊗[R] M`
  under `f ⊗ id`, for a linear map `f : N → S`, exactly when its coordinates in a base-changed
  basis lie in the range of `f`.
* `Module.Basis.baseChange_map_equivFun_baseChange`: coordinates in the base change of `b.map f`
  of the base change of `f`.
* `Module.Basis.map_baseChange_repr`: applying a scalar map to a coordinate in a base-changed
  basis agrees with first mapping the tensor and then taking its coordinate.
* `Module.Basis.baseChange_repr_smul`: an action on the coefficient algebra acts coordinatewise
  in every base-changed basis.
* `Module.Basis.eq_baseChange_repr_tmul_of_subsingleton`: over a basis with at most one index,
  every element of a scalar extension is the pure tensor of its unique coordinate with the
  corresponding basis vector.
* `Module.Basis.baseChange_toMatrix_baseChange`: change-of-basis matrices between base-changed
  bases are obtained by mapping entries.
* `Module.Basis.toMatrix_map_algebraMap_eq_one`: a change of basis that becomes trivial after
  extending scalars to `S` maps to `1` over `S`.
* `Module.Basis.map_toMatrixAlgEquiv_baseChange`: matrices in base-changed bases commute with
  scalar maps when the represented endomorphisms are intertwined by tensor-product base change.
* `Module.Basis.toMatrix_baseChange_baseChange`: matrices of scalar-extended linear maps
  are obtained by mapping entries.
* `Module.Basis.baseChange_equivFun_sum_smul`: coordinates in `e.baseChange S` of
  `∑ i, c i • (1 ⊗ₜ e i)` are `c`.
* `Module.Basis.baseChange_equivFun_map`: coordinates in `c.baseChange T` of
  `TensorProduct.map σ f` for `σ : S →ₗ[R] T` and `f : M →ₗ[R] N` are obtained by multiplying the
  `σ`-twisted `e.baseChange S`-coordinates by `(LinearMap.toMatrix e c f).map (algebraMap R T)`.
* `Module.Basis.iterate_map_tensorProduct_apply_eq_smul`: the tensor product of two bases of
  eigenvectors of the iterates is a basis of eigenvectors, with the products of the eigenvalues.
* `TauCeti.piTensorEquiv`: coordinates of `(Fin m → R) ⊗[R] (Fin n → R)` in the reindexed tensor
  product of standard bases, storing the `(i, j)` coefficient at `finProdFinEquiv (i, j)`.
-/

public section

open TensorProduct
open scoped TensorProduct Matrix

namespace TensorProduct

universe u v w

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]

/-- The coordinates of a tensor in a basis `b` of the right factor are its contractions against
the coordinate functionals of `b`. -/
theorem equivFinsuppOfBasisRight_apply_eq_tensorComponent {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι R N) (x : M ⊗[R] N) (i : ι) :
    equivFinsuppOfBasisRight b x i = _root_.LinearMap.tensorComponent (b.coord i) x := by
  rw [equivFinsuppOfBasisRight_apply, _root_.LinearMap.tensorComponent_def, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- Equality of all contractions against the right factor detects equality in a tensor product
over a commutative semiring when the right factor is projective. -/
theorem tensor_eq_of_forall_tensorComponent_eq [Module.Projective R N] {x y : M ⊗[R] N}
    (h : ∀ φ : Module.Dual R N,
      _root_.LinearMap.tensorComponent (R := R) (M := M) φ x =
        _root_.LinearMap.tensorComponent (R := R) (M := M) φ y) :
    x = y := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R N)
  let b := Finsupp.basisSingleOne (R := R) (ι := N)
  have hmap : map LinearMap.id s x = map LinearMap.id s y := by
    apply (equivFinsuppOfBasisRight b (M := M)).injective
    ext i
    have hcoord :
        _root_.LinearMap.tensorComponent (b.coord i) (map LinearMap.id s x) =
        _root_.LinearMap.tensorComponent (b.coord i) (map LinearMap.id s y) := by
      simpa only [_root_.LinearMap.tensorComponent_map, LinearMap.id_apply] using
        h ((b.coord i).comp s)
    simpa only [equivFinsuppOfBasisRight_apply,
      _root_.LinearMap.tensorComponent_def, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap] using hcoord
  have := congrArg (map LinearMap.id (Finsupp.linearCombination R id)) hmap
  simpa only [map_map, LinearMap.id_comp, hs, map_id,
    LinearMap.id_apply] using this

/-- If the right factor is projective, then finitely many contractions of a tensor `x` against
functionals on this factor decide which linear maps of the left factor send `x` to zero. -/
theorem exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero [Module.Projective R N]
    (x : M ⊗[R] N) :
    ∃ s : Finset (Module.Dual R N), ∀ {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P),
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
theorem map_eq_zero_iff_forall_tensorComponent {P : Type*} [AddCommMonoid P] [Module R P]
    [Module.Projective R N] (f : M →ₗ[R] P) (x : M ⊗[R] N) :
    map f (LinearMap.id : N →ₗ[R] N) x = 0 ↔
      ∀ φ : Module.Dual R N, f (_root_.LinearMap.tensorComponent φ x) = 0 := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_⟩
  · have hφ := congrArg (_root_.LinearMap.tensorComponent φ) h
    rwa [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] at hφ
  · rw [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero]
    exact h φ

/-- Pure duals of two projective modules jointly detect equality of tensors with values
in any module. No projectivity is required of the value module. -/
theorem tensor_eq_of_forall_dualDistrib_eq {P : Type*} [AddCommMonoid P] [Module R P]
    [Module.Projective R M] [Module.Projective R N]
    {x y : (M ⊗[R] N) ⊗[R] P}
    (h : ∀ (α : Module.Dual R M) (β : Module.Dual R N),
      TensorProduct.lid R P (map (dualDistrib R M N (α ⊗ₜ[R] β)) LinearMap.id x) =
        TensorProduct.lid R P (map (dualDistrib R M N (α ⊗ₜ[R] β)) LinearMap.id y)) :
    x = y := by
  apply (TensorProduct.comm R (M ⊗[R] N) P).injective
  apply (TensorProduct.assoc R P M N).symm.injective
  apply tensor_eq_of_forall_tensorComponent_eq
  intro β
  apply tensor_eq_of_forall_tensorComponent_eq
  intro α
  have hc := fun z ↦ DFunLike.congr_fun
    (LinearMap.tensorComponent_comp_tensorComponent_assoc_symm_comm (P := P) α β) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
  rw [hc, hc]
  exact h α β

end TensorProduct

namespace Module.Basis

universe u v w

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]

/-- Contracting `∑ⱼ xⱼ ⊗ bⱼ` against the `i`-th coordinate functional of a basis `b` of the right
factor recovers the coefficient `xᵢ`. -/
theorem tensorComponent_coord_sum_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι R N)
    (x : ι → M) (i : ι) :
    LinearMap.tensorComponent (b.coord i) (∑ j, x j ⊗ₜ[R] b j) = x i := by
  classical
  simp [Finsupp.single_apply]

section EquivFinsuppOfBasisLeft

variable {ι : Type*} [DecidableEq ι] {P : Type*} [AddCommMonoid P] [Module R P]
variable (ℬ : Module.Basis ι R M)

/-- Coordinates in a basis of the left factor commute with maps of the right factor. -/
@[simp]
theorem equivFinsuppOfBasisLeft_lTensor_apply (g : N →ₗ[R] P) (x : M ⊗[R] N) (i : ι) :
    equivFinsuppOfBasisLeft ℬ (g.lTensor M x) i = g (equivFinsuppOfBasisLeft ℬ x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul m n => simp

/-- Over a basis of the left factor, a map of the right factor kills an element of the tensor
product exactly when it kills each of its coordinates. -/
theorem lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft (g : N →ₗ[R] P) (x : M ⊗[R] N) :
    g.lTensor M x = 0 ↔ ∀ i, g (equivFinsuppOfBasisLeft ℬ x i) = 0 := by
  rw [← (equivFinsuppOfBasisLeft ℬ).map_eq_zero_iff, Finsupp.ext_iff]
  simp

/-- **An element of `M ⊗ N` lies in `M ⊗ W` exactly when its coordinates lie in `W`**, for a
basis of `M`. -/
theorem mem_range_lTensor_subtype_iff (W : Submodule R N) (x : M ⊗[R] N) :
    x ∈ LinearMap.range (W.subtype.lTensor M) ↔ ∀ i, equivFinsuppOfBasisLeft ℬ x i ∈ W := by
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [equivFinsuppOfBasisLeft_lTensor_apply]
    exact (equivFinsuppOfBasisLeft ℬ y i).property
  · intro h
    -- Rebuild `x` from its coordinates: `x = ∑ ℬ i ⊗ xᵢ`, with every `xᵢ ∈ W`.
    refine ⟨∑ i ∈ (equivFinsuppOfBasisLeft ℬ x).support, ℬ i ⊗ₜ ⟨_, h i⟩, ?_⟩
    conv_rhs => rw [← (equivFinsuppOfBasisLeft ℬ).symm_apply_apply x,
      equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum]
    simp only [map_sum, LinearMap.lTensor_tmul, Submodule.subtype_apply]

end EquivFinsuppOfBasisLeft

/-- The coordinate functional of a tensor product of bases at `(i, j)` is the tensor product of the
coordinate functionals at `i` and at `j`. -/
theorem coord_tensorProduct {ι κ : Type*} (b : Basis ι R M) (c : Basis κ R N) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i, j) =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ[R] c.coord j) := by
  ext m n
  simp [mul_comm]

/-- Let `B` be an algebra over an `R`-algebra `A` with an `A`-basis `e`. If the coordinates in
`A ⊗[R] M` of an element `y` of `B ⊗[R] M` lie in an `A`-submodule `W`, then `y` is a
`B`-linear combination of images of elements of `W`. -/
theorem mem_span_rTensor_of_forall_rTensor_coord_mem {R A B M ι : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M] [Module R M] (e : Module.Basis ι A B)
    {W : Submodule A (A ⊗[R] M)} {y : B ⊗[R] M}
    (hy : ∀ i, AlgebraTensorModule.rTensor R M (e.coord i) y ∈ W) :
    y ∈ Submodule.span B ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M '' W) := by
  classical
  let κ := AlgebraTensorModule.cancelBaseChange R A B B M
  -- The coordinates of `κ x` are those of `x` as an element of `B ⊗[A] (A ⊗[R] M)`.
  have hκ (i : ι) (x : B ⊗[A] (A ⊗[R] M)) :
      AlgebraTensorModule.rTensor R M (e.coord i) (κ x) = equivFinsuppOfBasisLeft e x i := by
    induction x with
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    | tmul b z =>
      rw [equivFinsuppOfBasisLeft_apply_tmul_apply]
      induction z with
      | add x y hx hy => simp only [tmul_add, map_add, smul_add, hx, hy]
      | tmul a m => simp [κ, smul_tmul', mul_comm]
  rw [← Submodule.map_cancelBaseChange_baseChange]
  refine ⟨κ.symm y, ?_, κ.apply_symm_apply y⟩
  obtain ⟨x, hx⟩ := (e.mem_range_lTensor_subtype_iff W (κ.symm y)).2 fun i ↦ by
    rw [← hκ, κ.apply_symm_apply]
    exact hy i
  exact ⟨x, hx⟩

section DualBasis

variable {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]

/-- The dual basis of a tensor product basis is the image of the tensor products of the dual
bases under `TensorProduct.dualDistrib`. -/
theorem dualBasis_tensorProduct_apply (b : Basis ι R M) (c : Basis κ R N) (i : ι) (j : κ) :
    (b.tensorProduct c).dualBasis (i, j) =
      TensorProduct.dualDistrib R M N (b.dualBasis i ⊗ₜ c.dualBasis j) := by
  simp only [coe_dualBasis, coord_tensorProduct]

end DualBasis

section Iterate

variable {ι κ : Type*} {σ : R →+* R}

/-- **Tensor products of eigenbases.** If the vectors of the bases `e` and `f` are eigenvectors of
`Φ ^ n` and `Φ' ^ n`, with `Φ ^ n (e i) = α i • e i` and `Φ' ^ n (f j) = β j • f j`, then the
vectors of the tensor product basis are eigenvectors of `(Φ ⊗ Φ') ^ n`, with
`(Φ ⊗ Φ') ^ n (e i ⊗ f j) = (α i * β j) • (e i ⊗ f j)`. -/
theorem iterate_map_tensorProduct_apply_eq_smul {e : Basis ι R M} {f : Basis κ R N}
    {Φ : M →ₛₗ[σ] M} {Φ' : N →ₛₗ[σ] N} {n : ℕ} {α : ι → R} {β : κ → R}
    (he : ∀ i, Φ^[n] (e i) = α i • e i) (hf : ∀ j, Φ'^[n] (f j) = β j • f j) (p : ι × κ) :
    (TensorProduct.map Φ Φ')^[n] (e.tensorProduct f p) = (α p.1 * β p.2) • e.tensorProduct f p := by
  rw [tensorProduct_apply', TensorProduct.iterate_map_tmul_eq_smul (he p.1) (hf p.2)]

end Iterate

end Module.Basis

namespace TensorProduct

variable {R M N P ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

-- For free `M`, both sides are read off coordinatewise in a basis of `M`.
private theorem forall_lTensor_eq_zero_iff_mem_range_of_free [Module.Free R M]
    (f : ι → N →ₗ[R] P) (x : M ⊗[R] N) :
    (∀ j, (f j).lTensor M x = 0) ↔
      x ∈ LinearMap.range ((⨅ j, LinearMap.ker (f j)).subtype.lTensor M) := by
  classical
  let b := Module.Free.chooseBasis R M
  simp_rw [b.mem_range_lTensor_subtype_iff, b.lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft,
    Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_comm

/-- **The common kernel of the maps `1 ⊗ f_j` on `M ⊗ N` is `M ⊗ ⋂ ker f_j`**, for a projective
module `M`. -/
theorem forall_lTensor_eq_zero_iff_mem_range [Module.Projective R M] (f : ι → N →ₗ[R] P)
    (x : M ⊗[R] N) :
    (∀ j, (f j).lTensor M x = 0) ↔
      x ∈ LinearMap.range ((⨅ j, LinearMap.ker (f j)).subtype.lTensor M) := by
  constructor
  · -- Push `x` into the free module `M →₀ R` retracting onto `M`, and pull the witness back.
    intro hx
    obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
    obtain ⟨z, hz⟩ := (forall_lTensor_eq_zero_iff_mem_range_of_free f (s.rTensor N x)).mp
      fun j ↦ by rw [LinearMap.lTensor_rTensor_comm, hx j, map_zero]
    refine ⟨(Finsupp.linearCombination R id).rTensor _ z, ?_⟩
    rw [LinearMap.lTensor_rTensor_comm, hz, ← LinearMap.rTensor_comp_apply, hs,
      LinearMap.rTensor_id_apply]
  · rintro ⟨z, rfl⟩ j
    have h0 : f j ∘ₗ (⨅ j, LinearMap.ker (f j)).subtype = 0 := by
      ext ⟨y, hy⟩
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hy j)
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero,
      LinearMap.zero_apply]

end TensorProduct

namespace TauCeti

/-- **The scalar extension of a module to a division ring `K` has a basis of elements `1 ⊗ m`**,
since these elements span it. -/
theorem exists_basis_forall_eq_one_tmul (R K M : Type*) [CommSemiring R] [DivisionRing K]
    [Algebra R K] [AddCommMonoid M] [Module R M] :
    ∃ (s : Set (K ⊗[R] M)) (b : Module.Basis s K (K ⊗[R] M)), ∀ i, ∃ m : M, b i = 1 ⊗ₜ m := by
  let := Module.addCommMonoidToAddCommGroup K (M := K ⊗[R] M)
  have hspan := (span_one_tmul_eq_top (R := R) (A := K) (X := (id : M → M))
    (by rw [Set.range_id, Submodule.span_univ])).ge
  exact ⟨_, .ofSpan hspan, fun i ↦
    (Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩).imp fun _ ↦ Eq.symm⟩

end TauCeti

namespace Submodule

variable {R M N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module.Projective R N]

/-- A tensor lies in the tensor product with a submodule exactly when all its contractions
against linear functionals on the projective right factor lie in that submodule. -/
theorem tensor_mem_range_iff_forall_tensorComponent_mem (S : Submodule R M) (z : M ⊗[R] N) :
    z ∈ LinearMap.range (TensorProduct.map S.subtype (LinearMap.id : N →ₗ[R] N)) ↔
      ∀ f : N →ₗ[R] R, LinearMap.tensorComponent f z ∈ S := by
  constructor
  · rintro ⟨w, hw⟩ f
    rw [← hw]
    have h := LinearMap.tensorComponent_map f S.subtype (LinearMap.id : N →ₗ[R] N) w
    rw [LinearMap.comp_id] at h
    rw [h]
    exact (LinearMap.tensorComponent f w).property
  · intro h
    classical
    -- Push `z` into `M ⊗ (N →₀ R)`, where membership is read off in a basis, and pull the witness
    -- back along the retraction of `N →₀ R` onto `N`.
    obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R N)
    obtain ⟨w, hw⟩ := (Finsupp.basisSingleOne.mem_range_lTensor_subtype_iff S
      (TensorProduct.comm R M (N →₀ R) (s.lTensor M z))).mpr fun i ↦ by
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply, LinearMap.rTensor_comm,
          TensorProduct.lid_comm, ← LinearMap.lTensor_comp_apply]
        simpa only [LinearMap.tensorComponent_def, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap] using h (Finsupp.basisSingleOne.coord i ∘ₗ s)
    refine ⟨(Finsupp.linearCombination R id).lTensor S (TensorProduct.comm R _ _ w), ?_⟩
    rw [← LinearMap.rTensor_def, ← LinearMap.lTensor_rTensor_comm, LinearMap.rTensor_comm, hw,
      TensorProduct.comm_comm, ← LinearMap.lTensor_comp_apply, hs, LinearMap.lTensor_id_apply]

end Submodule

namespace Module.Basis

universe u v w x

variable {R : Type u} [CommSemiring R]
variable {M : Type x} [AddCommMonoid M] [Module R M]
variable {ι : Type*}

section Repr

variable {S : Type v} [Semiring S] [Algebra R S]
variable {T : Type w} [Semiring T] [Algebra R T]

/-- Scalar extension of a basis commutes with reindexing it. -/
theorem baseChange_reindex {ι' : Type*} (b : Basis ι R M) (e : ι ≃ ι') :
    (b.reindex e).baseChange S = (b.baseChange S).reindex e :=
  eq_of_apply_eq fun i => by simp

/-- Scalar extension of a product basis is transported to the product of the extended bases
by the tensor-product distributivity equivalence. -/
theorem baseChange_prod {κ N : Type*} [AddCommMonoid N] [Module R N]
    (b : Basis ι R M) (c : Basis κ R N) :
    ((b.prod c).baseChange S).map (TensorProduct.prodRight R S S M N) =
      (b.baseChange S).prod (c.baseChange S) := by
  ext i <;> cases i <;> simp

/-- Scalar extension of a tensor product basis is transported to the tensor product of the
extended bases by the canonical distributivity equivalence. -/
theorem baseChange_tensorProduct {A κ N : Type*} [CommSemiring A] [Algebra R A]
    [AddCommMonoid N] [Module R N] (b : Basis ι R M) (c : Basis κ R N) :
    ((b.tensorProduct c).baseChange A).map (AlgebraTensorModule.distribBaseChange R A M N) =
      (b.baseChange A).tensorProduct (c.baseChange A) := by
  apply Basis.eq_of_apply_eq
  rintro ⟨i, j⟩
  simp [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

/-- In a base-changed basis, the coordinate vector of `s ⊗ₜ b i` is `Finsupp.single i s`. -/
theorem baseChange_repr_tmul_basis (b : Basis ι R M) (s : S) (i : ι) :
    (b.baseChange S).repr (s ⊗ₜ[R] b i) = Finsupp.single i s := by
  have h : s ⊗ₜ[R] b i = s • b.baseChange S i := by
    rw [baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, repr_self, Finsupp.smul_single_one]

/-- In a base-changed basis, the coordinate vector of a pure tensor `s ⊗ₜ m` is `s` times the
scalar extension of `b.repr m` along `algebraMap R S`. -/
theorem baseChange_repr_tmul_eq_smul_mapRange (b : Basis ι R M) (s : S) (m : M) :
    (b.baseChange S).repr (s ⊗ₜ[R] m) =
      s • (b.repr m).mapRange (algebraMap R S) (map_zero _) := by
  ext i
  simp [Algebra.smul_def, Algebra.commutes]

/-- In a base-changed basis, the coordinate vector of `1 ⊗ₜ m` is the scalar extension of
`b.repr m` along `algebraMap R S`. -/
theorem baseChange_repr_one_tmul (b : Basis ι R M) (m : M) :
    (b.baseChange S).repr ((1 : S) ⊗ₜ[R] m) =
      (b.repr m).mapRange (algebraMap R S) (map_zero _) := by
  rw [b.baseChange_repr_tmul_eq_smul_mapRange, one_smul]

/-- A tensor is defined over the base ring if all its coordinates are. -/
theorem exists_one_tmul_eq_of_baseChange_repr_mem_range (b : Basis ι R M) (y : S ⊗[R] M)
    (hy : ∀ i, (b.baseChange S).repr y i ∈ Set.range (algebraMap R S)) :
    ∃ m : M, (1 : S) ⊗ₜ[R] m = y := by
  have hr : (b.baseChange S).repr y ∈ Set.range (Finsupp.mapRange (α := ι)
      (algebraMap R S) (map_zero _)) := by rw [Finsupp.range_mapRange]; exact hy
  obtain ⟨c, hc⟩ := hr
  refine ⟨b.repr.symm c, (b.baseChange S).repr.injective ?_⟩
  rw [b.baseChange_repr_one_tmul, LinearEquiv.apply_symm_apply, hc]

/-- **Tensors in the image of `N ⊗[R] M`, in coordinates.** For a linear map `f : N → S` and a
basis `b` of `M`, a tensor of `S ⊗[R] M` lies in the image of `f ⊗ id` exactly when all of its
coordinates in the base-changed basis `b.baseChange S` lie in the range of `f`. -/
theorem mem_range_rTensor_iff {N : Type*} [AddCommMonoid N] [Module R N] (b : Basis ι R M)
    (f : N →ₗ[R] S) {x : S ⊗[R] M} :
    x ∈ LinearMap.range (f.rTensor M) ↔
      ∀ i, (b.baseChange S).repr x i ∈ LinearMap.range f := by
  constructor
  · rintro ⟨y, rfl⟩ i
    induction y using TensorProduct.inductionOn with
    | tmul a m => exact ⟨b.repr m i • a, by simp [Algebra.smul_def, Algebra.commutes]⟩
    | add y z hy hz => simpa using add_mem hy hz
  · intro h
    choose a ha using h
    rw [← (b.baseChange S).linearCombination_repr x, Finsupp.linearCombination_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦
      ⟨a i ⊗ₜ b i, by simp [ha, smul_tmul']⟩

/-- In a base-changed basis, the coordinates of `1 ⊗ₜ m` are those of `m`, mapped along
`algebraMap R S`. -/
@[simp]
theorem baseChange_equivFun_one_tmul [Finite ι] (b : Basis ι R M) (m : M) (i : ι) :
    (b.baseChange S).equivFun ((1 : S) ⊗ₜ[R] m) i = algebraMap R S (b.equivFun m i) := by
  simp [baseChange_repr_one_tmul]

/-- In a base-changed basis, the vector with coordinates `algebraMap R S (x i)` is `1 ⊗ₜ v`, where
`v` has coordinates `x` in the original basis. -/
@[simp]
theorem baseChange_equivFun_symm_algebraMap [Finite ι] (b : Basis ι R M) (x : ι → R) :
    (b.baseChange S).equivFun.symm (fun i => algebraMap R S (x i)) =
      (1 : S) ⊗ₜ[R] b.equivFun.symm x := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  simp [baseChange_equivFun_one_tmul]

/-- The coordinates of `f_S x` in the base change of the basis `b.map f` are those of `x` in the
base change of `b`, for a linear isomorphism `f`. -/
theorem baseChange_map_equivFun_baseChange {N : Type*} [AddCommMonoid N] [Module R N] [Finite ι]
    (b : Basis ι R M) (f : M ≃ₗ[R] N) (x : S ⊗[R] M) :
    ((b.map f).baseChange S).equivFun (f.baseChange R S M N x) = (b.baseChange S).equivFun x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => ext i; simp [baseChange_repr_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inverse coordinate equivalence of a base-changed basis sends `Finsupp.single i s` to
`s ⊗ₜ b i`. -/
theorem baseChange_repr_symm_single (b : Basis ι R M) (i : ι) (s : S) :
    (b.baseChange S).repr.symm (Finsupp.single i s) = s ⊗ₜ[R] b i := by
  rw [repr_symm_single, baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Coordinates in a base-changed basis are natural in the scalar-extension algebra. -/
@[simp] theorem map_baseChange_repr (b : Basis ι R M) (φ : S →ₗ[R] T)
    (z : S ⊗[R] M) (i : ι) :
    φ ((b.baseChange S).repr z i) =
      (b.baseChange T).repr
        (TensorProduct.map φ LinearMap.id z) i := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul s m => simp

/-- Acting on the coefficient of a tensor acts coordinatewise in a base-changed basis. -/
theorem baseChange_repr_smul {G : Type*} [Monoid G] [DistribMulAction G S] [SMulCommClass R G S]
    (b : Basis ι R M) (g : G) (x : S ⊗[R] M) (i : ι) :
    (b.baseChange S).repr (g • x) i = g • (b.baseChange S).repr x i := by
  let _ : SMulCommClass G R S := SMulCommClass.symm _ _ _
  rw [← TauCeti.tensorProductMap_toLinearMap_eq_smul]
  exact (b.map_baseChange_repr (DistribSMul.toLinearMap R S g) x i).symm

/-- Over a basis with at most one index, every element of a scalar extension is the pure tensor
of its unique coordinate with the corresponding basis vector.  This isolates the tensor
bookkeeping needed to reduce statements about rank-at-most-one scalar extensions to scalar
multiples of a single vector. -/
theorem eq_baseChange_repr_tmul_of_subsingleton [Subsingleton ι] (b : Basis ι R M)
    (z : S ⊗[R] M) (i : ι) :
    z = (b.baseChange S).repr z i ⊗ₜ b i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  conv_lhs => rw [← (b.baseChange S).sum_repr z]
  rw [Fintype.sum_subsingleton _ i, baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

/-- In `e.baseChange S`, the coordinate vector of `∑ i, c i • (1 ⊗ₜ e i)` is `c`. -/
theorem baseChange_equivFun_sum_smul [Fintype ι] (e : Basis ι R M) (c : ι → S) :
    (e.baseChange S).equivFun (∑ i, c i • ((1 : S) ⊗ₜ[R] e i)) = c := by
  simp_rw [← Basis.baseChange_apply]
  ext k
  rw [Basis.equivFun_apply, Basis.repr_sum_self]

end Repr

section Matrix

variable {S : Type v} [CommSemiring S] [Algebra R S]
variable {T : Type w} [CommSemiring T] [Algebra R T]

/-- The change-of-basis matrix between two base-changed bases is the entrywise scalar extension
of the change-of-basis matrix between the original bases. -/
@[simp] theorem baseChange_toMatrix_baseChange {ι' : Type*} (b : Basis ι R M)
    (b' : Basis ι' R M) :
    (b.baseChange S).toMatrix (b'.baseChange S) = (b.toMatrix b').map (algebraMap R S) := by
  ext i j
  simp [toMatrix_apply, baseChange_apply, Algebra.smul_def]

/-- **Changing a lifted basis.** If two bases `b, b'` of `M` agree after extending scalars to `S`,
that is `1 ⊗ b i = 1 ⊗ b' i` in `S ⊗[R] M`, then the change-of-basis matrix maps to `1` over `S`.
For `S` the residue field of a local ring, two bases lifting the same residual basis differ by a
matrix reducing to `1`. -/
theorem toMatrix_map_algebraMap_eq_one [DecidableEq ι] (b b' : Basis ι R M)
    (h : ∀ i, (1 : S) ⊗ₜ[R] b i = 1 ⊗ₜ b' i) :
    (b.toMatrix b').map (algebraMap R S) = 1 := by
  rw [← baseChange_toMatrix_baseChange,
    show b'.baseChange S = b.baseChange S from eq_of_apply_eq fun i ↦ by simp [h], toMatrix_self]

variable [Fintype ι] [DecidableEq ι]

/-- The matrix of a scalar-extended linear map is the entrywise scalar extension of its
matrix in the original source and target bases. -/
@[simp] theorem toMatrix_baseChange_baseChange {κ N : Type*} [Finite κ]
    [AddCommMonoid N] [Module R N] (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N) :
    LinearMap.toMatrix (b.baseChange S) (c.baseChange S) (f.baseChange S) =
      (LinearMap.toMatrix b c f).map (algebraMap R S) := by
  ext i j
  simp [LinearMap.toMatrix_apply, baseChange_apply, Algebra.smul_def]

/-- Matrices in base-changed bases commute with a scalar map when the corresponding
endomorphisms are intertwined by tensor-product base change. -/
theorem map_toMatrixAlgEquiv_baseChange (b : Basis ι R M) (φ : S →ₐ[R] T)
    (f : S ⊗[R] M →ₗ[S] S ⊗[R] M) (g : T ⊗[R] M →ₗ[T] T ⊗[R] M)
    (h : ∀ z, TensorProduct.map φ.toLinearMap LinearMap.id (f z) =
      g (TensorProduct.map φ.toLinearMap LinearMap.id z)) :
    (LinearMap.toMatrixAlgEquiv (b.baseChange S) f).map φ =
      LinearMap.toMatrixAlgEquiv (b.baseChange T) g := by
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.toMatrixAlgEquiv_apply, ← AlgHom.toLinearMap_apply,
    map_baseChange_repr b φ.toLinearMap]
  apply congrArg (fun z => (b.baseChange T).repr z i)
  rw [h]
  simp only [baseChange_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, map_one]

/-- In `c.baseChange T`, the tensor map `σ ⊗ f` of an `R`-linear map `σ : S →ₗ[R] T` and an
`R`-linear map `f : M →ₗ[R] N` multiplies the `σ`-twisted `e.baseChange S`-coordinate vector on the
left by `(LinearMap.toMatrix e c f).map (algebraMap R T)`. -/
theorem baseChange_equivFun_map {κ N : Type*} [Finite κ] [AddCommMonoid N] [Module R N]
    (e : Basis ι R M) (c : Basis κ R N) (σ : S →ₗ[R] T) (f : M →ₗ[R] N) (x : S ⊗[R] M) :
    (c.baseChange T).equivFun (TensorProduct.map σ f x) =
      (LinearMap.toMatrix e c f).map (algebraMap R T) *ᵥ
        fun i ↦ σ ((e.baseChange S).equivFun x i) := by
  have hcomp : TensorProduct.map σ f x =
      f.baseChange T (TensorProduct.map σ LinearMap.id x) := by
    rw [LinearMap.baseChange_eq_lTensor, ← LinearMap.comp_apply, LinearMap.lTensor,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  have hrepr : ⇑((e.baseChange T).repr (TensorProduct.map σ LinearMap.id x)) =
      fun i ↦ σ ((e.baseChange S).equivFun x i) := by
    ext i
    rw [← map_baseChange_repr e σ, Basis.equivFun_apply]
  have hmat := LinearMap.toMatrix_mulVec_repr (e.baseChange T) (c.baseChange T)
    (f.baseChange T) (TensorProduct.map σ LinearMap.id x)
  rw [toMatrix_baseChange_baseChange, hrepr] at hmat
  rw [hcomp]
  ext j
  rw [Basis.equivFun_apply, ← hmat]

end Matrix

end Module.Basis

namespace TauCeti

section PiTensorEquiv

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Coordinates of `(Fin m → R) ⊗[R] (Fin n → R)` in the tensor product of the standard bases,
reindexed by `finProdFinEquiv` so that the `(i, j)` coefficient sits at `finProdFinEquiv (i, j)`. -/
noncomputable def piTensorEquiv (m n : ℕ) :
    (Fin m → R) ⊗[R] (Fin n → R) ≃ₗ[R] (Fin (m * n) → R) :=
  (((Pi.basisFun R (Fin m)).tensorProduct (Pi.basisFun R (Fin n))).reindex
    finProdFinEquiv).equivFun

/-- Sending elementary tensors of coordinate vectors to the flattened standard basis
is the coordinate equivalence of the tensor product. -/
theorem tensorProduct_basisFun_equiv (m n : ℕ) :
    ((Pi.basisFun R (Fin m)).tensorProduct (Pi.basisFun R (Fin n))).equiv
      (Pi.basisFun R (Fin (m * n))) finProdFinEquiv = piTensorEquiv R m n :=
  Module.Basis.equiv_piBasisFun _ _

/-- On a pure tensor `u ⊗ₜ v`, the coordinate at `finProdFinEquiv (i, j)` is `u i * v j`. -/
@[simp] theorem piTensorEquiv_tmul_apply {m n : ℕ} (u : Fin m → R) (v : Fin n → R)
    (i : Fin m) (j : Fin n) :
    piTensorEquiv R m n (u ⊗ₜ v) (finProdFinEquiv (i, j)) = u i * v j := by
  rw [piTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr,
    Pi.basisFun_repr, smul_eq_mul, mul_comm]

/-- A single coordinate at `finProdFinEquiv (i, j)` corresponds to the pure tensor of single
coordinates `Pi.single i r ⊗ₜ Pi.single j 1`. -/
@[simp] theorem piTensorEquiv_symm_single {m n : ℕ} (i : Fin m) (j : Fin n) (r : R) :
    (piTensorEquiv R m n).symm (Pi.single (finProdFinEquiv (i, j)) r) =
      Pi.single i r ⊗ₜ Pi.single j 1 := by
  apply (piTensorEquiv R m n).injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [piTensorEquiv_tmul_apply]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

/-- In `piTensorEquiv` coordinates, `TensorProduct.map f g` acts on rows by `g` and then on
columns by `f`, matching the Kronecker-product formula on `Fin (m * n) → R`. -/
theorem piTensorEquiv_map_apply {m n m' n' : ℕ} (f : (Fin m → R) →ₗ[R] (Fin m' → R))
    (g : (Fin n → R) →ₗ[R] (Fin n' → R)) (z : (Fin m → R) ⊗[R] (Fin n → R))
    (i : Fin m') (j : Fin n') :
    piTensorEquiv R m' n' (TensorProduct.map f g z) (finProdFinEquiv (i, j)) =
      f (fun i' ↦ g (fun j' ↦ piTensorEquiv R m n z (finProdFinEquiv (i', j'))) j) i := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.map_tmul, piTensorEquiv_tmul_apply]
    have hrow : ∀ i', (fun j' ↦ u i' * v j') = u i' • v := fun _ ↦ rfl
    simp_rw [hrow, map_smul, Pi.smul_apply, smul_eq_mul]
    have hcol : (fun i' ↦ u i' * g v j) = g v j • u := funext fun _ ↦ mul_comm _ _
    rw [hcol, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    have hrow : ∀ i', (fun j' ↦ piTensorEquiv R m n x (finProdFinEquiv (i', j')) +
        piTensorEquiv R m n y (finProdFinEquiv (i', j'))) =
      (fun j' ↦ piTensorEquiv R m n x (finProdFinEquiv (i', j'))) +
        (fun j' ↦ piTensorEquiv R m n y (finProdFinEquiv (i', j'))) := fun _ ↦ rfl
    simp_rw [hrow, map_add, Pi.add_apply]
    rw [← Pi.add_def, map_add, Pi.add_apply]

end PiTensorEquiv

end TauCeti
