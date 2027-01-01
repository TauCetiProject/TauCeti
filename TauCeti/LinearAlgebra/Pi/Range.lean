/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.SupIndep

/-!
# Ranges of linear maps into and out of products

`LinearMap.range_lsum`: the range of the linear map out of a finite product given by linear maps
`f i` out of the factors is the sum of the ranges of the `f i`.

`LinearMap.range_pi_eq_top`: linear maps `p k : M → A k` to finitely many modules are jointly
surjective if there are linear maps `J k : A k → M` with `p k ∘ J k = id` and `p k ∘ J l = 0` for
`k ≠ l`. These are the first two of the three identities of `LinearMap.IsPiDecomposition`.

For a linear map `e` out of a product `∀ i, T i`, the images `range (e ∘ₗ single R T i)` of the
individual factors span the range of `e` if there are finitely many factors
(`LinearMap.iSup_range_comp_single`). If `e` is injective, these images are independent
(`LinearMap.iSupIndep_range_comp_single`) and each is a copy of the factor
(`LinearMap.equivRangeCompSingle`).

`LinearMap.isInternal_range_single`: the ranges of the inclusions `LinearMap.single` of the factors
of a finite product form an internal direct sum.
-/

public section

open LinearMap

/-- The range of the linear map out of a finite product given by linear maps `f i` out of the
factors is the sum of the ranges of the `f i`. -/
theorem LinearMap.range_lsum {R ι M : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module R M] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] (S : Type*) [Semiring S] [Module S M] [SMulCommClass R S M]
    (f : ∀ i, A i →ₗ[R] M) : range (lsum R A S f) = ⨆ i, range (f i) := by
  rw [range_eq_map, ← iSup_range_single, Submodule.map_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [← range_comp]
  exact congrArg range (LinearMap.ext (lsum_piSingle R A S f i))

/-- Linear maps `p k : M → A k` to finitely many modules are jointly surjective if there are linear
maps `J k : A k → M` such that `p k ∘ J k = id` and `p k ∘ J l = 0` for `k ≠ l`. -/
theorem LinearMap.range_pi_eq_top {R ι M : Type*} [Semiring R] [Finite ι] [AddCommMonoid M]
    [Module R M] {A : ι → Type*} [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]
    {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k} (hself : ∀ k, p k ∘ₗ J k = LinearMap.id)
    (hne : ∀ k l, k ≠ l → p k ∘ₗ J l = 0) : range (LinearMap.pi p) = ⊤ := by
  have := Fintype.ofFinite ι
  refine range_eq_top.mpr fun x ↦ ⟨∑ k, J k (x k), funext fun k ↦ ?_⟩
  simp_rw [LinearMap.pi_apply, map_sum, ← LinearMap.comp_apply]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by rw [hne k l hl.symm, LinearMap.zero_apply]) (by simp),
    hself, LinearMap.id_apply]

namespace LinearMap

variable {R ι M : Type*} [Semiring R] [DecidableEq ι] {T : ι → Type*} [∀ i, AddCommMonoid (T i)]
  [∀ i, Module R (T i)] [AddCommMonoid M] [Module R M]

/-- The images of the individual factors under an injective linear map out of a product are
independent. -/
theorem iSupIndep_range_comp_single (e : (∀ i, T i) →ₗ[R] M) (he : Function.Injective e) :
    iSupIndep fun i ↦ range (e ∘ₗ single R T i) := by
  refine iSupIndep_def.2 fun i ↦ ?_
  have h := disjoint_single_single R T {i} {i}ᶜ disjoint_compl_right
  simpa [Submodule.map_iSup, range_comp] using Submodule.disjoint_map he h

/-- The images of the individual factors under a linear map out of a finite product span its
range. -/
theorem iSup_range_comp_single [Finite ι] (e : (∀ i, T i) →ₗ[R] M) :
    ⨆ i, range (e ∘ₗ single R T i) = range e := by
  simp_rw [range_comp, ← Submodule.map_iSup, iSup_range_single, Submodule.map_top]

/-- An injective linear map out of a product identifies each factor with its image. -/
noncomputable def equivRangeCompSingle (e : (∀ i, T i) →ₗ[R] M) (he : Function.Injective e)
    (i : ι) : T i ≃ₗ[R] range (e ∘ₗ single R T i) :=
  LinearEquiv.ofInjective _ (he.comp (Pi.single_injective i))

@[simp]
theorem coe_equivRangeCompSingle_apply (e : (∀ i, T i) →ₗ[R] M) (he : Function.Injective e)
    (i : ι) (x : T i) : (e.equivRangeCompSingle he i x : M) = e (Pi.single i x) :=
  (rfl)

end LinearMap

/-- The ranges of the inclusions `LinearMap.single` of the factors of a finite product form an
internal direct sum. -/
theorem LinearMap.isInternal_range_single {R ι : Type*} [Ring R] [Finite ι] [DecidableEq ι]
    {φ : ι → Type*} [∀ i, AddCommGroup (φ i)] [∀ i, Module R (φ i)] :
    DirectSum.IsInternal fun i ↦ range (single R φ i) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (iSup_range_single R φ)
  simpa only [id_comp] using
    iSupIndep_range_comp_single (LinearMap.id (R := R)) Function.injective_id
