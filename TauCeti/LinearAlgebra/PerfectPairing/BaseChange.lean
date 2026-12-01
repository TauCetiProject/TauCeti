/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Extension of scalars of a pairing

A bilinear pairing `p : M →ₗ[R] N →ₗ[R] R` extends along an `R`-algebra `S` to an `S`-bilinear
pairing of `S ⊗[R] M` with `S ⊗[R] N`, determined by

```text
(a ⊗ m, b ⊗ n) ↦ a * b * p m n.
```

When one side is finite and free, extension of scalars preserves perfectness. The point is that the
dual of a finite free module commutes with base change (`IsBaseChange.toDualBaseChange`), so the
extended pairing is the base change of the equivalence `M ≃ Dual R N` followed by that
identification. Over a field this is the usual statement that a nondegenerate pairing of
finite-dimensional spaces stays nondegenerate after extending the field; over `ℤ` it makes the
rational scalar extension of a root datum a root pairing over `ℚ`.

When `M = N`, the extended pairing is Mathlib's `LinearMap.BilinForm.baseChange`
(`LinearMap.BilinForm.baseChange_eq_baseChangePairing`); the construction here allows the two
sides to differ, as they do for the weights and coweights of a root pairing.

## Main definitions

* `LinearMap.baseChangePairing`: the extension of scalars of a pairing along an `R`-algebra `S`.

## Main results

* `LinearMap.baseChangePairing_tmul_tmul`: the extended pairing on pure tensors.
* `LinearMap.flip_baseChangePairing`: extending scalars commutes with swapping the two sides.
* `LinearMap.ker_baseChangePairing`: the left kernel of a bilinear pairing commutes with free
  scalar extension.
* `LinearMap.BilinForm.baseChange_eq_baseChangePairing`: for a bilinear form, the extended
  pairing is the base change of the form.
* `LinearMap.bijective_baseChangePairing`: if `p` is bijective onto `Dual R N` and `N` is finite
  and free, then the extended pairing is bijective onto `Dual S (S ⊗[R] N)`.
* `LinearMap.tensorProduct_mk_injective_of_injective`: for a faithful algebra `S`, the map
  `m ↦ 1 ⊗ m` is injective on the nondegenerate side of a pairing.
* `LinearMap.isPerfPair_baseChangePairing`: the extension of a perfect pairing with a finite free
  side is perfect; for a bilinear form this is the instance
  `LinearMap.BilinForm.isPerfPair_baseChange`.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R M N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The extension of scalars of a pairing `p : M × N → R` along an `R`-algebra `S`: the
`S`-bilinear pairing of `S ⊗[R] M` with `S ⊗[R] N` sending `(a ⊗ m, b ⊗ n)` to `a * b * p m n`. -/
noncomputable def baseChangePairing (p : M →ₗ[R] N →ₗ[R] R) :
    S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S :=
  (Dual.baseChange S ∘ₗ p).liftBaseChange S

variable (p : M →ₗ[R] N →ₗ[R] R)

@[simp]
theorem baseChangePairing_tmul_tmul (a b : S) (m : M) (n : N) :
    p.baseChangePairing S (a ⊗ₜ m) (b ⊗ₜ n) = a * b * algebraMap R S (p m n) := by
  simp [baseChangePairing, Algebra.smul_def]
  ring

/-- Extending scalars commutes with swapping the two sides of a pairing. -/
theorem flip_baseChangePairing :
    (p.baseChangePairing S).flip = p.flip.baseChangePairing S := by
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [mul_comm]

/-- If `p` is injective on the left and `algebraMap R S` is injective, then so is `m ↦ 1 ⊗ m`:
the extended pairing sends `(1 ⊗ m, 1 ⊗ n)` to the image of `p m n`. -/
theorem tensorProduct_mk_injective_of_injective [FaithfulSMul R S] (hp : Function.Injective p) :
    Function.Injective (TensorProduct.mk R S M 1) := by
  refine fun m m' h ↦ hp (LinearMap.ext fun n ↦ FaithfulSMul.algebraMap_injective R S ?_)
  simpa using congr($(congrArg (p.baseChangePairing S) h) (1 ⊗ₜ n))

/-- On the `M`-side, the extended pairing is the base change of `p`, viewed as a map into
`Dual R N`, followed by the identification of `S ⊗[R] Dual R N` with `Dual S (S ⊗[R] N)`. -/
theorem baseChangePairing_eq_toDualBaseChange_comp [Free R N] [Module.Finite R N] :
    p.baseChangePairing S =
      ((TensorProduct.isBaseChange R N S).toDualBaseChange.toLinearMap ∘ₗ p.baseChange S) := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine (TensorProduct.isBaseChange R N S).algHom_ext _ _ fun n ↦ ?_
  simpa using ((TensorProduct.isBaseChange R N S).toDualBaseChange_tmul a (p m) n).symm

/-- If `p` identifies `M` with `Dual R N` and `N` is finite and free, then the extended pairing
identifies `S ⊗[R] M` with `Dual S (S ⊗[R] N)`. -/
theorem bijective_baseChangePairing [Free R N] [Module.Finite R N]
    (hp : Function.Bijective p) : Function.Bijective (p.baseChangePairing S) := by
  rw [baseChangePairing_eq_toDualBaseChange_comp]
  exact (TensorProduct.isBaseChange R N S).toDualBaseChange.bijective.comp
    ((LinearEquiv.ofBijective p hp).baseChange R S _ _).bijective

/-- **Extension of scalars preserves perfect pairings.** If `p` is perfect and `N` is finite and
free, then the extended pairing of `S ⊗[R] M` with `S ⊗[R] N` is perfect over `S`. (The module `M`
is then finite and free too, being isomorphic to `Dual R N`.) -/
instance isPerfPair_baseChangePairing [p.IsPerfPair] [Free R N] [Module.Finite R N] :
    (p.baseChangePairing S).IsPerfPair := by
  have : Free R M := .of_equiv p.toPerfPair.symm
  have : Module.Finite R M := .equiv p.toPerfPair.symm
  refine ⟨p.bijective_baseChangePairing S (IsPerfPair.bijective_left p), ?_⟩
  rw [flip_baseChangePairing]
  exact p.flip.bijective_baseChangePairing S (IsPerfPair.bijective_right p)

/-- For a bilinear form, the extended pairing is the base change of the form. -/
theorem BilinForm.baseChange_eq_baseChangePairing (B : LinearMap.BilinForm R M) :
    B.baseChange S = B.baseChangePairing S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp [Algebra.smul_def, mul_comm]

/-- **Extension of scalars preserves perfect bilinear forms** on a finite free module. -/
instance BilinForm.isPerfPair_baseChange (B : LinearMap.BilinForm R M) [B.IsPerfPair] [Free R M]
    [Module.Finite R M] : (B.baseChange S).IsPerfPair := by
  rw [BilinForm.baseChange_eq_baseChangePairing]
  infer_instance

omit S M N in
/-- **The left kernel of a bilinear pairing commutes with free scalar extension.** Given a bilinear
pairing `B : M →ₗ[R] N →ₗ[R] R` between two possibly equal `R`-modules, the left kernel of its
scalar extension `B.baseChangePairing A` is the base change of the left kernel of `B` when `A` is
`R`-free. -/
theorem ker_baseChangePairing {A M N : Type*} [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module.Free R A]
    (B : M →ₗ[R] N →ₗ[R] R) :
    LinearMap.ker (B.baseChangePairing A) = (LinearMap.ker B).baseChange A := by
  classical
  refine le_antisymm (fun x hx => ?_) (Submodule.baseChange_le_iff_le_comap.2 fun m hm => ?_)
  · let b := Module.Free.chooseBasis R A
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
    -- Evaluating the extended pairing and then taking a scalar coordinate is the same as
    -- evaluating the original pairing on the corresponding tensor coordinate.
    have hcoord (z : A ⊗[R] M) (i) (n : N) :
        B (e z i) n = b.repr (B.baseChangePairing A z (1 ⊗ₜ[R] n)) i := by
      induction z with
      | tmul a m =>
        simp [e, ← Algebra.commutes, ← Algebra.smul_def, mul_comm (B m n)]
      | add z z' hz hz' => simp [hz, hz']
    have hmem (i) : e x i ∈ LinearMap.ker B :=
      LinearMap.ext fun n => by simpa [LinearMap.mem_ker.1 hx] using hcoord x i n
    rw [← e.symm_apply_apply x, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ =>
      Submodule.tmul_mem_baseChange_of_mem _ (hmem i)
  · rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
      LinearMap.mem_ker]
    refine TensorProduct.AlgebraTensorModule.ext fun a' n => ?_
    simp [LinearMap.mem_ker.1 hm]

end LinearMap
