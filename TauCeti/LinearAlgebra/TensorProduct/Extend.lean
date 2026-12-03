/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Extending linear maps to tensor products via base change to a field

Let `R → S` be a map of commutative semirings, `K` a field with an `S`-algebra structure, `A` an
`S`-module (hence an `R`-module), `M` an `R`-module, and `N` a `K`-module. Any `S`-linear map
`μ : A ⊗[R] M →ₗ[S] N` corresponds by adjunction to `A →ₗ[S] (M →ₗ[R] N)`, which extends uniquely
to `K ⊗[S] A →ₗ[K] (M →ₗ[R] N)`. Since `K` is a field, `K`-linear maps out of `K ⊗[S] A` can be
prescribed freely on a `K`-linearly independent family or outside a subspace. Pulling back along
`a ↦ 1 ⊗ₜ a` yields `S`-linear extensions `μ : A ⊗[R] M →ₗ[S] N` of arbitrary `f : M →ₗ[R] N`,
characterized by `(1 : K) ⊗ₜ[S] a ≠ 0` (or `Nontrivial (K ⊗[S] A)` when `A` is an `S`-algebra and
`a = 1`).

## Main results

* `TauCeti.TensorProduct.tmul_ne_zero_of_linearMap_tmul_ne_zero`: `μ (a ⊗ₜ m) ≠ 0` implies
  `(1 : K) ⊗ₜ[S] a ≠ 0` in `K ⊗[S] A`.
* `TauCeti.TensorProduct.exists_linearMap_tmul_eq_and_eq_zero_of_notMem`,
  `TauCeti.TensorProduct.exists_linearMap_tmul_eq_of_tmul_ne_zero`,
  `TauCeti.TensorProduct.forall_exists_linearMap_tmul_eq_iff`: extension of `f` on `a ⊗ₜ m`
  (optionally vanishing on `P ⊗ M`) and exact `iff` characterization.
* `TauCeti.TensorProduct.exists_linearMap_tmul_eq_of_linearIndependent`: simultaneous extension on
  a family whose images in `K ⊗[S] A` are `K`-linearly independent.
* `TauCeti.TensorProduct.exists_linearMap_one_tmul_eq`,
  `TauCeti.TensorProduct.forall_exists_linearMap_one_tmul_eq_iff`,
  `TauCeti.TensorProduct.exists_linearMap_one_tmul_eq_of_isDomain`,
  `TauCeti.TensorProduct.exists_linearMap_one_tmul_eq_of_flat_left`: `a = 1` specializations for
  an `S`-algebra `A`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/FrameTheorem.lean`
  (`New.Lift.KummerChart.JumpLattice.exists_functional_extend`).
-/

public section

open TensorProduct
open scoped TensorProduct

namespace TauCeti.TensorProduct

section Semiring

variable {R S K A M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [CommSemiring K]
  [Algebra S K] [AddCommMonoid A] [Module R A] [Module S A] [IsScalarTower R S A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]

/-- If an `S`-linear map `μ : A ⊗[R] M →ₗ[S] N` is nonzero on `a ⊗ₜ m`, then
`(1 : K) ⊗ₜ[S] a ≠ 0` in `K ⊗[S] A`. -/
theorem tmul_ne_zero_of_linearMap_tmul_ne_zero {a : A} {m : M} {μ : A ⊗[R] M →ₗ[S] N}
    (hμ : μ (a ⊗ₜ[R] m) ≠ 0) : (1 : K) ⊗ₜ[S] a ≠ 0 := by
  let g : A →ₗ[S] N :=
    { toFun := fun b ↦ μ (b ⊗ₜ[R] m)
      map_add' := fun b₁ b₂ ↦ by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun s b ↦ by rw [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] }
  intro h0
  exact hμ (by simpa [g] using congrArg (LinearMap.liftBaseChange K g) h0)

end Semiring

section Field

variable {R S K A M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Field K]
  [Algebra S K] [AddCommGroup A] [Module R A] [Module S A] [IsScalarTower R S A] [AddCommMonoid M]
  [Module R M] [AddCommGroup N] [Module R N] [Module S N] [Module K N] [IsScalarTower R S N]
  [IsScalarTower S K N] [SMulCommClass R K N]

/-- If `(1 : K) ⊗ₜ[S] a ∉ P.baseChange K` for a submodule `P : Submodule S A`, then every
`f : M →ₗ[R] N` extends to `μ : A ⊗[R] M →ₗ[S] N` vanishing on `P ⊗ M` with `μ (a ⊗ₜ m) = f m`. -/
theorem exists_linearMap_tmul_eq_and_eq_zero_of_notMem (P : Submodule S A) {a : A}
    (ha : (1 : K) ⊗ₜ[S] a ∉ P.baseChange K) (f : M →ₗ[R] N) :
    ∃ μ : A ⊗[R] M →ₗ[S] N,
      (∀ b ∈ P, ∀ m : M, μ (b ⊗ₜ[R] m) = 0) ∧ ∀ m : M, μ (a ⊗ₜ[R] m) = f m := by
  obtain ⟨Ψ, hΨ_zero, hΨ_a⟩ :=
    LinearMap.exists_extend_of_notMem (K := K) (p := P.baseChange K)
      (v := (1 : K) ⊗ₜ[S] a) (0 : P.baseChange K →ₗ[K] (M →ₗ[R] N)) ha f
  refine ⟨AlgebraTensorModule.lift ((LinearMap.liftBaseChangeEquiv K).symm Ψ),
    fun b hb m ↦ ?_, fun m ↦ DFunLike.congr_fun hΨ_a m⟩
  exact DFunLike.congr_fun
    (LinearMap.congr_fun hΨ_zero ⟨(1 : K) ⊗ₜ[S] b, Submodule.tmul_mem_baseChange_of_mem 1 hb⟩) m

/-- If `(1 : K) ⊗ₜ[S] a ≠ 0` in `K ⊗[S] A`, then every `f : M →ₗ[R] N` extends to an `S`-linear
map `μ : A ⊗[R] M →ₗ[S] N` with `μ (a ⊗ₜ m) = f m` for all `m : M`. -/
theorem exists_linearMap_tmul_eq_of_tmul_ne_zero {a : A} (ha : (1 : K) ⊗ₜ[S] a ≠ 0)
    (f : M →ₗ[R] N) : ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ (a ⊗ₜ[R] m) = f m :=
  (exists_linearMap_tmul_eq_and_eq_zero_of_notMem (⊥ : Submodule S A)
    (by simpa [Submodule.baseChange_bot] using ha) f).imp fun _ h ↦ h.right

/-- When `M →ₗ[R] N` is nontrivial, every `f : M →ₗ[R] N` extends to `μ : A ⊗[R] M →ₗ[S] N` with
`μ (a ⊗ₜ m) = f m` if and only if `(1 : K) ⊗ₜ[S] a ≠ 0` in `K ⊗[S] A`. -/
theorem forall_exists_linearMap_tmul_eq_iff [Nontrivial (M →ₗ[R] N)] (a : A) :
    (∀ f : M →ₗ[R] N, ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ (a ⊗ₜ[R] m) = f m) ↔
      (1 : K) ⊗ₜ[S] a ≠ 0 := by
  refine ⟨fun h ↦ ?_, exists_linearMap_tmul_eq_of_tmul_ne_zero⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : M →ₗ[R] N)
  obtain ⟨m, hm⟩ : ∃ m : M, f m ≠ 0 := by_contra fun h0 ↦ hf (LinearMap.ext (by simpa using h0))
  obtain ⟨μ, hμ⟩ := h f
  exact tmul_ne_zero_of_linearMap_tmul_ne_zero (by rwa [hμ m])

/-- If `a : ι → A` has `K`-linearly independent images `(1 : K) ⊗ₜ[S] a i` in `K ⊗[S] A`, then
any family `f : ι → (M →ₗ[R] N)` extends to a single `μ : A ⊗[R] M →ₗ[S] N` with
`μ (a i ⊗ₜ m) = f i m` for all `i` and `m`. -/
theorem exists_linearMap_tmul_eq_of_linearIndependent {ι : Type*} {a : ι → A}
    (ha : LinearIndependent K fun i ↦ (1 : K) ⊗ₜ[S] a i) (f : ι → (M →ₗ[R] N)) :
    ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ (i : ι) (m : M), μ (a i ⊗ₜ[R] m) = f i m := by
  classical
  have hs : LinearIndepOn K id (Set.range fun i ↦ (1 : K) ⊗ₜ[S] a i) := ha.linearIndepOn_id
  let b := Module.Basis.extend hs
  let g : hs.extend (Set.subset_univ _) → (M →ₗ[R] N) :=
    fun x ↦ if hx : ∃ i, (1 : K) ⊗ₜ[S] a i = x.val then f hx.choose else 0
  refine ⟨AlgebraTensorModule.lift ((LinearMap.liftBaseChangeEquiv K).symm (b.constr K g)),
    fun i m ↦ ?_⟩
  have hex : ∃ j, (1 : K) ⊗ₜ[S] a j = (1 : K) ⊗ₜ[S] a i := ⟨i, rfl⟩
  have hΨ : b.constr K g ((1 : K) ⊗ₜ[S] a i) = f i := by
    simpa [b, g, Module.Basis.extend_apply_self, hex, ha.injective hex.choose_spec] using
      b.constr_basis K g ⟨(1 : K) ⊗ₜ[S] a i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  exact DFunLike.congr_fun hΨ m

end Field

section Algebra

variable {R S K A M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Field K]
  [Algebra S K] [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [AddCommMonoid M]
  [Module R M] [AddCommGroup N] [Module R N] [Module S N] [Module K N] [IsScalarTower R S N]
  [IsScalarTower S K N] [SMulCommClass R K N]

/-- If `K ⊗[S] A` is nontrivial, then every `f : M →ₗ[R] N` extends to an `S`-linear map
`μ : A ⊗[R] M →ₗ[S] N` satisfying `μ (1 ⊗ₜ m) = f m` for all `m : M`. -/
theorem exists_linearMap_one_tmul_eq [Nontrivial (K ⊗[S] A)] (f : M →ₗ[R] N) :
    ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ ((1 : A) ⊗ₜ[R] m) = f m :=
  exists_linearMap_tmul_eq_of_tmul_ne_zero (one_ne_zero : (1 : K ⊗[S] A) ≠ 0) f

/-- When `M →ₗ[R] N` is nontrivial, every `f : M →ₗ[R] N` extends to `μ : A ⊗[R] M →ₗ[S] N` with
`μ (1 ⊗ₜ m) = f m` if and only if `K ⊗[S] A` is nontrivial. -/
theorem forall_exists_linearMap_one_tmul_eq_iff [Nontrivial (M →ₗ[R] N)] :
    (∀ f : M →ₗ[R] N, ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ ((1 : A) ⊗ₜ[R] m) = f m) ↔
      Nontrivial (K ⊗[S] A) := by
  rw [forall_exists_linearMap_tmul_eq_iff (K := K) (1 : A), ← Algebra.TensorProduct.one_def]
  exact ⟨fun h ↦ nontrivial_of_ne 1 0 h, fun _ ↦ one_ne_zero⟩

/-- If `A` is a domain and both `algebraMap S K` and `algebraMap S A` are injective, then every
`f : M →ₗ[R] N` extends to `μ : A ⊗[R] M →ₗ[S] N` satisfying `μ (1 ⊗ₜ m) = f m` for all `m : M`. -/
theorem exists_linearMap_one_tmul_eq_of_isDomain {S : Type*} [CommRing S] [IsDomain A]
    [Algebra R S] [Algebra S K] [Algebra S A] [IsScalarTower R S A] [Module S N]
    [IsScalarTower R S N] [IsScalarTower S K N]
    (hK : Function.Injective (algebraMap S K)) (hA : Function.Injective (algebraMap S A))
    (f : M →ₗ[R] N) : ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ ((1 : A) ⊗ₜ[R] m) = f m :=
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S K A hK hA
  exists_linearMap_one_tmul_eq (K := K) f

/-- If `K` is flat over `S` and `algebraMap S A` is injective, then every `f : M →ₗ[R] N` extends
to `μ : A ⊗[R] M →ₗ[S] N` satisfying `μ (1 ⊗ₜ m) = f m` for all `m : M`. -/
theorem exists_linearMap_one_tmul_eq_of_flat_left {S : Type*} [CommRing S] [Algebra R S]
    [Algebra S K] [Algebra S A] [IsScalarTower R S A] [Module S N] [IsScalarTower R S N]
    [IsScalarTower S K N] [Module.Flat S K] (hA : Function.Injective (algebraMap S A))
    (f : M →ₗ[R] N) : ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ ((1 : A) ⊗ₜ[R] m) = f m :=
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left S K A hA
  exists_linearMap_one_tmul_eq (K := K) f

end Algebra

end TauCeti.TensorProduct
