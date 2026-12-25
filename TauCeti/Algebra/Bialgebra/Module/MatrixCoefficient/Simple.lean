/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Bialgebra.Module.MatrixCoefficient
public import TauCeti.RingTheory.Semisimple.Burnside

/-!
# Matrix coefficients of non-isomorphic simple modules are linearly independent

Let `A` be an algebra over a field `K` and `(Mᵢ)` a family of finite-dimensional `A`-modules. The
matrix coefficients `c_{φ,m}(a) = φ (a • m)` of the `Mᵢ`, elements of the full linear dual
`TauCeti.ConvolutionDual K A` of `A`, assemble into one linear map

`⨁ᵢ Mᵢ* ⊗ Mᵢ → A*`

(`TauCeti.ConvolutionDual.directSumMatrixCoefficientTensor`), whose range is the sum of the spans
of the matrix coefficients of the `Mᵢ`. This file proves that it is injective when the `Mᵢ` are
pairwise non-isomorphic and `A` acts on each of them through all of `End_K(Mᵢ)`
(`TauCeti.ConvolutionDual.directSumMatrixCoefficientTensor_injective_of_surjective`); each nonzero
`Mᵢ` is then simple. The action map of a semisimple module is surjective as soon as the module is
split, that is, its `A`-linear endomorphisms are scalars
(`Algebra.lsmul_surjective_of_forall_end_eq_smul`), with no assumption on `K`
(`TauCeti.ConvolutionDual.directSumMatrixCoefficientTensor_injective_of_forall_end_eq_smul`).
Over an algebraically closed field every finite-dimensional simple module is split.

The proof is Jacobson density for finitely many simple modules at once,
`IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`. If `a` acts on `Mⱼ` as the rank-one
map `m ↦ ψ m • w` and as zero on finitely many other `Mᵢ`, the value at `a` of the image of
`x ∈ ⨁ᵢ Mᵢ* ⊗ Mᵢ` is `ψ (Tⱼ w)`, where `Tⱼ` is the endomorphism of `Mⱼ` represented by the
component `xⱼ` (`TauCeti.ConvolutionDual.matrixCoefficientTensor_apply_of_smul_eq`). So the image
of `x` determines every `Tⱼ`, hence every component of `x`.

In the other direction, a semisimple module whose simple submodules are all isomorphic to members
of the family has no matrix coefficients beyond those of the family
(`TauCeti.ConvolutionDual.matrixCoefficientSubmodule_le_iSup_of_isSemisimpleModule`). Hence, if
`(Mᵢ)` contains one copy of each split simple module occurring in a family of finite-dimensional
semisimple modules, and each `Mᵢ` embeds into a member of that family, the coefficient maps
identify `⨁ᵢ Mᵢ* ⊗ Mᵢ` with the span of the matrix coefficients of the family
(`TauCeti.ConvolutionDual.directSumMatrixCoefficientTensorEquiv`). This is the shape of the
decomposition `O_q = ⨁_λ V(λ)* ⊗ V(λ)`, as vector spaces, of the algebra of representative
functions spanned by the matrix coefficients of the finite-dimensional type 1 modules of a
quantized enveloping algebra at a parameter that is not a root of unity.

## Main definitions and results

* `TauCeti.ConvolutionDual.matrixCoefficientTensor_injective_of_surjective`: if `A` acts on a
  finite free module `M` through all of `End(M)`, then `M* ⊗ M → A*` is injective.
* `TauCeti.ConvolutionDual.directSumMatrixCoefficientTensor`: the map `⨁ᵢ Mᵢ* ⊗ Mᵢ → A*`, with
  range the sum of the spans of the matrix coefficients
  (`TauCeti.ConvolutionDual.range_directSumMatrixCoefficientTensor`).
* `TauCeti.ConvolutionDual.directSumMatrixCoefficientTensor_injective_of_surjective`: its
  injectivity for pairwise non-isomorphic modules with surjective action maps, and
  `TauCeti.ConvolutionDual.iSupIndep_matrixCoefficientSubmodule_of_surjective`: the independence
  of the spans of their matrix coefficients.
* `TauCeti.ConvolutionDual.directSumMatrixCoefficientTensorEquiv`: the resulting linear
  isomorphism of `⨁ᵢ Mᵢ* ⊗ Mᵢ` with the sum of the spans of the matrix coefficients.
* `TauCeti.ConvolutionDual.matrixCoefficientSubmodule_le_iSup_of_isSemisimpleModule`: the matrix
  coefficients of a semisimple module lie in the span of those of any family containing its simple
  submodules up to isomorphism.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  §7.11.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Definition 5.8.5 and Exercise 5.8.6.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics 131,
  Springer, 1991, §11, for the density theorem.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.ConvolutionDual

section CommSemiring

variable {R : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- If `a` acts on `M` as the rank-one map `m ↦ ψ m • w`, the matrix coefficient of a tensor
`z ∈ M* ⊗ M` at `a` is `ψ` applied to the image of `w` under the endomorphism represented by `z`:
for `z = φ ⊗ v` both sides are `ψ v * φ w`. -/
theorem matrixCoefficientTensor_apply_of_smul_eq {M : Type*} [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] {a : A} {ψ : Module.Dual R M} {w : M}
    (ha : ∀ m : M, a • m = ψ m • w) (z : Module.Dual R M ⊗[R] M) :
    matrixCoefficientTensor A z a = ψ (dualTensorHom R M M z w) := by
  induction z using TensorProduct.inductionOn with
  | tmul φ v => simp [ha, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The matrix coefficient map of `M`, with its codomain restricted to the span of the matrix
coefficients of `M`. -/
private noncomputable def matrixCoefficientTensorCodRestrict (M : Type*) [AddCommMonoid M]
    [Module R M] [Module A M] [IsScalarTower R A M] :
    Module.Dual R M ⊗[R] M →ₗ[R] matrixCoefficientSubmodule R A M :=
  (matrixCoefficientTensor (R := R) (M := M) A).codRestrict _ fun z =>
    (mem_matrixCoefficientSubmodule_iff A).mpr ⟨z, rfl⟩

private theorem matrixCoefficientTensorCodRestrict_surjective (M : Type*) [AddCommMonoid M]
    [Module R M] [Module A M] [IsScalarTower R A M] :
    Function.Surjective (matrixCoefficientTensorCodRestrict (R := R) A M) := by
  rintro ⟨c, hc⟩
  obtain ⟨z, rfl⟩ := (mem_matrixCoefficientSubmodule_iff A).mp hc
  exact ⟨z, rfl⟩

variable (R) {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, Module A (M i)] [∀ i, IsScalarTower R A (M i)]

/-- The matrix coefficient maps `Mᵢ* ⊗ Mᵢ → A*` of a family of modules, assembled on the direct
sum `⨁ᵢ Mᵢ* ⊗ Mᵢ`. On the summand of `Mᵢ` it sends `φ ⊗ m` to the matrix coefficient
`a ↦ φ (a • m)`. -/
noncomputable def directSumMatrixCoefficientTensor :
    (⨁ i, Module.Dual R (M i) ⊗[R] M i) →ₗ[R] ConvolutionDual R A :=
  DirectSum.toModule R ι _ fun _ => matrixCoefficientTensor A

/-- On the summand of `Mᵢ`, `directSumMatrixCoefficientTensor` is the matrix coefficient map of
`Mᵢ`. -/
@[simp]
theorem directSumMatrixCoefficientTensor_lof (i : ι) (z : Module.Dual R (M i) ⊗[R] M i) :
    directSumMatrixCoefficientTensor R A M (DirectSum.lof R ι _ i z) =
      matrixCoefficientTensor A z := by
  rw [directSumMatrixCoefficientTensor, DirectSum.toModule_lof]

/-- The assembled matrix coefficient map sends an element of the direct sum to the sum of the
matrix coefficients of its components, over any finite set outside which it vanishes. -/
theorem directSumMatrixCoefficientTensor_apply_eq_sum (x : ⨁ i, Module.Dual R (M i) ⊗[R] M i)
    {s : Finset ι} (hs : ∀ i ∉ s, x i = 0) :
    directSumMatrixCoefficientTensor R A M x = ∑ i ∈ s, matrixCoefficientTensor A (x i) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of x]
  rw [map_sum]
  simp_rw [← DirectSum.lof_eq_of R, directSumMatrixCoefficientTensor_lof]
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · by_contra h
    exact DFinsupp.mem_support_iff.mp hi (hs i h)
  · rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

/-- The assembled matrix coefficient map factors through the direct sum of the spans of the matrix
coefficients of the `Mᵢ`. -/
private theorem directSumMatrixCoefficientTensor_eq_comp :
    directSumMatrixCoefficientTensor R A M =
      DirectSum.coeLinearMap (fun i => matrixCoefficientSubmodule R A (M i)) ∘ₗ
        DirectSum.lmap fun i => matrixCoefficientTensorCodRestrict (R := R) A (M i) := by
  ext i z
  simp [matrixCoefficientTensorCodRestrict]

/-- The range of the assembled matrix coefficient map is the sum of the spans of the matrix
coefficients of the `Mᵢ`. -/
theorem range_directSumMatrixCoefficientTensor :
    LinearMap.range (directSumMatrixCoefficientTensor R A M) =
      ⨆ i, matrixCoefficientSubmodule R A (M i) := by
  rw [directSumMatrixCoefficientTensor_eq_comp, LinearMap.range_comp_of_range_eq_top,
    DirectSum.range_coeLinearMap]
  exact LinearMap.range_eq_top.mpr <|
    (DirectSum.lmap_surjective _).mpr fun i => matrixCoefficientTensorCodRestrict_surjective A _

/-- If the assembled matrix coefficient map is injective, the spans of the matrix coefficients of
the `Mᵢ` are independent. -/
theorem iSupIndep_matrixCoefficientSubmodule_of_injective
    (h : Function.Injective (directSumMatrixCoefficientTensor R A M)) :
    iSupIndep fun i => matrixCoefficientSubmodule R A (M i) := by
  -- `DirectSum.coeLinearMap` is by definition `DFinsupp.lsum` of the inclusions.
  refine iSupIndep_of_dfinsupp_lsum_injective _ <| Function.Injective.of_comp_right ?_ <|
    (DirectSum.lmap_surjective _).mpr fun i => matrixCoefficientTensorCodRestrict_surjective A (M i)
  rw [directSumMatrixCoefficientTensor_eq_comp] at h
  exact h

end CommSemiring

section CommRing

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] [Module.Free R M] [Module.Finite R M]

/-- **Matrix coefficients of a module with dense action are linearly independent.** If `A` acts on
a finite free module `M` through all of `End(M)`, the matrix coefficient map `M* ⊗ M → A*` is
injective. -/
theorem matrixCoefficientTensor_injective_of_surjective
    (hs : Function.Surjective (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)) :
    Function.Injective (matrixCoefficientTensor (R := R) (M := M) A) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => (dualTensorHomEquiv R M M).injective ?_
  refine LinearMap.ext fun w => (Module.forall_dual_apply_eq_zero_iff R _).mp fun ψ => ?_
  obtain ⟨a, ha⟩ := hs (dualTensorHom R M M (ψ ⊗ₜ w))
  have hval := matrixCoefficientTensor_apply_of_smul_eq A
    (fun m => by simpa using LinearMap.congr_fun ha m) z
  rw [hz] at hval
  simpa [← toLinearMap_dualTensorHomEquiv] using hval.symm

end CommRing

section Field

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module A (M i)]
  [∀ i, IsScalarTower K A (M i)] [∀ i, FiniteDimensional K (M i)]

/-- **Matrix coefficients of non-isomorphic simple modules are linearly independent.** For
pairwise non-isomorphic finite-dimensional modules `Mᵢ` on which `A` acts through all of
`End_K(Mᵢ)`, the matrix coefficient map `⨁ᵢ Mᵢ* ⊗ Mᵢ → A*` is injective. Each nonzero `Mᵢ` is then
simple (`IsSimpleModule.of_lsmul_surjective`). -/
theorem directSumMatrixCoefficientTensor_injective_of_surjective [DecidableEq ι]
    (hM : Pairwise fun i j => IsEmpty (M i ≃ₗ[A] M j))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul K K (M i) : A →ₐ[K] Module.End K (M i))) :
    Function.Injective (directSumMatrixCoefficientTensor K A M) := by
  classical
  refine fun x y hxy => DirectSum.ext fun j => (dualTensorHomEquiv K (M j) (M j)).injective ?_
  refine LinearMap.ext fun w => sub_eq_zero.mp <|
    (Module.forall_dual_apply_eq_zero_iff K _).mp fun ψ => ?_
  rw [map_sub, sub_eq_zero]
  -- Density on the finitely many modules indexed by `s` gives `a` acting on `Mⱼ` as the
  -- rank-one map `m ↦ ψ m • w`, and as zero on the other `Mᵢ` with `i ∈ s`. It applies to the
  -- nonzero modules among them, which are simple; on a zero module every element acts as any map.
  set s := insert j (x.support ∪ y.support)
  let t := s.filter fun i => Nontrivial (M i)
  have (i : t) : IsSimpleModule A (M i) :=
    have := (Finset.mem_filter.mp i.property).2
    IsSimpleModule.of_lsmul_surjective (hs i)
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective
    (T := fun i : t => M i) (fun i i' hii' => hM (Subtype.coe_injective.ne hii'))
    (fun i => hs i) fun i => dualTensorHom K (M i) (M i)
      (Pi.single (M := fun i => Module.Dual K (M i)) j ψ i ⊗ₜ Pi.single (M := M) j w i)
  have ha' (i : ι) (hi : i ∈ s) (m : M i) :
      a • m = Pi.single (M := fun i => Module.Dual K (M i)) j ψ i m • Pi.single (M := M) j w i := by
    by_cases hnt : Nontrivial (M i)
    · simpa using LinearMap.congr_fun (ha ⟨i, Finset.mem_filter.mpr ⟨hi, hnt⟩⟩) m
    · have := not_nontrivial_iff_subsingleton.mp hnt
      exact Subsingleton.elim _ _
  -- So the image of any `z` supported in `s` takes at `a` the value `ψ (Tⱼ w)`, where `Tⱼ` is
  -- the endomorphism represented by the component `zⱼ`.
  have key (z : ⨁ i, Module.Dual K (M i) ⊗[K] M i) (hz : ∀ i ∉ s, z i = 0) :
      directSumMatrixCoefficientTensor K A M z a = ψ (dualTensorHom K (M j) (M j) (z j) w) := by
    rw [directSumMatrixCoefficientTensor_apply_eq_sum K A M z hz, WithConv.ofConv_sum,
      LinearMap.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_insert_self j _)
        fun i hi hij => ?_]
    · simpa using matrixCoefficientTensor_apply_of_smul_eq A (ha' j (Finset.mem_insert_self j _)) _
    · rw [matrixCoefficientTensor_apply_of_smul_eq A (ha' i hi) _]
      simp [Pi.single_eq_of_ne hij]
  have hx := key x fun i hi => DFinsupp.notMem_support_iff.mp fun h =>
    hi (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hy := key y fun i hi => DFinsupp.notMem_support_iff.mp fun h =>
    hi (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  simpa [← toLinearMap_dualTensorHomEquiv, hxy, hy] using hx.symm

/-- The spans of the matrix coefficients of pairwise non-isomorphic finite-dimensional modules on
which `A` acts through all of `End_K(Mᵢ)` are independent. -/
theorem iSupIndep_matrixCoefficientSubmodule_of_surjective
    (hM : Pairwise fun i j => IsEmpty (M i ≃ₗ[A] M j))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul K K (M i) : A →ₐ[K] Module.End K (M i))) :
    iSupIndep fun i => matrixCoefficientSubmodule K A (M i) := by
  classical
  exact iSupIndep_matrixCoefficientSubmodule_of_injective K A M
    (directSumMatrixCoefficientTensor_injective_of_surjective hM hs)

/-- For pairwise non-isomorphic finite-dimensional modules on which `A` acts through all of
`End_K(Mᵢ)`, the matrix coefficient maps identify `⨁ᵢ Mᵢ* ⊗ Mᵢ` with the sum of the spans of the
matrix coefficients of the `Mᵢ`. -/
noncomputable def directSumMatrixCoefficientTensorEquiv [DecidableEq ι]
    (hM : Pairwise fun i j => IsEmpty (M i ≃ₗ[A] M j))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul K K (M i) : A →ₐ[K] Module.End K (M i))) :
    (⨁ i, Module.Dual K (M i) ⊗[K] M i) ≃ₗ[K] ↥(⨆ i, matrixCoefficientSubmodule K A (M i)) :=
  (LinearEquiv.ofInjective _ (directSumMatrixCoefficientTensor_injective_of_surjective hM hs)).trans
    (LinearEquiv.ofEq _ _ (range_directSumMatrixCoefficientTensor K A M))

/-- The isomorphism `directSumMatrixCoefficientTensorEquiv` is the assembled matrix coefficient
map. -/
@[simp]
theorem coe_directSumMatrixCoefficientTensorEquiv_apply [DecidableEq ι]
    (hM : Pairwise fun i j => IsEmpty (M i ≃ₗ[A] M j))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul K K (M i) : A →ₐ[K] Module.End K (M i)))
    (x : ⨁ i, Module.Dual K (M i) ⊗[K] M i) :
    (directSumMatrixCoefficientTensorEquiv hM hs x : ConvolutionDual K A) =
      directSumMatrixCoefficientTensor K A M x :=
  (rfl)

/-- **Matrix coefficients of non-isomorphic split simple modules are linearly independent.** For
pairwise non-isomorphic finite-dimensional semisimple modules `Mᵢ` whose `A`-linear endomorphisms
are scalars (so that each nonzero `Mᵢ` is simple), the matrix coefficient map
`⨁ᵢ Mᵢ* ⊗ Mᵢ → A*` is injective. No assumption on `K` is needed. -/
theorem directSumMatrixCoefficientTensor_injective_of_forall_end_eq_smul [DecidableEq ι]
    [∀ i, IsSemisimpleModule A (M i)] (hM : Pairwise fun i j => IsEmpty (M i ≃ₗ[A] M j))
    (hend : ∀ i, ∀ g : Module.End A (M i), ∃ c : K, ∀ m, g m = c • m) :
    Function.Injective (directSumMatrixCoefficientTensor K A M) :=
  directSumMatrixCoefficientTensor_injective_of_surjective hM fun i =>
    Algebra.lsmul_surjective_of_forall_end_eq_smul (hend i)

end Field

section Semisimple

variable {R A ι : Type*} [CommSemiring R] [Ring A] [Algebra R A] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module A (M i)]
  [∀ i, IsScalarTower R A (M i)]

/-- A semisimple module whose simple submodules are all isomorphic to members of the family `M`
has no matrix coefficients beyond those of the family. -/
theorem matrixCoefficientSubmodule_le_iSup_of_isSemisimpleModule {N : Type*} [AddCommGroup N]
    [Module R N] [Module A N] [IsScalarTower R A N] [IsSemisimpleModule A N]
    (hN : ∀ S : Submodule A N, IsSimpleModule A S → ∃ i, Nonempty (S ≃ₗ[A] M i)) :
    matrixCoefficientSubmodule R A N ≤ ⨆ i, matrixCoefficientSubmodule R A (M i) := by
  have htop : ⨆ S : {S : Submodule A N | IsSimpleModule A S}, (S : Submodule A N) = ⊤ := by
    rw [← sSup_eq_iSup', IsSemisimpleModule.sSup_simples_eq_top]
  refine (matrixCoefficientSubmodule_le_iSup_of_iSup_eq_top A htop).trans <| iSup_le fun S => ?_
  obtain ⟨i, ⟨e⟩⟩ := hN S S.property
  rw [matrixCoefficientSubmodule_congr A e]
  exact le_iSup (fun i => matrixCoefficientSubmodule R A (M i)) i

end Semisimple

end TauCeti.ConvolutionDual
