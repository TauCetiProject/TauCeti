/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Extension of scalars of a pairing

A bilinear pairing `p : M →ₗ[R] N →ₗ[R] R` extends along an `R`-algebra `S` to an `S`-bilinear
pairing of `S ⊗[R] M` with `S ⊗[R] N`, determined by

```text
(a ⊗ m, b ⊗ n) ↦ a * b * p m n.
```

When one side is finite and projective, extension of scalars preserves perfectness. The point is
that the dual of a finite projective module commutes with base change
(`TauCeti.Module.Dual.baseChangeEvaluationEquiv`), so the extended pairing is the base change of the
equivalence `M ≃ Dual R N` followed by that identification. Over a field this is the usual statement
that a nondegenerate pairing of finite-dimensional spaces stays nondegenerate after extending the
field; over `ℤ` it makes the rational scalar extension of a root datum a root pairing over `ℚ`.

When `M = N`, the extended pairing is Mathlib's `LinearMap.BilinForm.baseChange`
(`LinearMap.BilinForm.baseChange_eq_baseChangePairing`); the construction here allows the two
sides to differ, as they do for the weights and coweights of a root pairing.

A bilinear map `p : M →ₗ[R] N →ₗ[R] L` with values in a module `L`, for instance in a line, extends
in the same way to one with values in `S ⊗[R] L`. If `N` is finite and projective and `p` identifies
`M` with the module of linear maps `N → L`, the same holds after extension of scalars.

## Main definitions

* `LinearMap.baseChangePairing`: the extension of scalars of a pairing along an `R`-algebra `S`.
* `LinearMap.baseChange₂`: the extension of scalars of a bilinear map with values in a module.

## Main results

* `LinearMap.baseChangePairing_tmul_tmul`: the extended pairing on pure tensors.
* `LinearMap.flip_baseChangePairing`: extending scalars commutes with swapping the two sides.
* `LinearMap.baseChangePairing_compl₁₂`, `LinearMap.baseChangePairing_smul`: extending scalars
  commutes with precomposition by linear maps and with scalar multiplication.
* `LinearMap.BilinForm.baseChange_eq_baseChangePairing`: for a bilinear form, the extended
  pairing is the base change of the form.
* `LinearMap.baseChangePairing_eq_baseChangeEvaluation_comp`: the extended pairing is the base
  change of `p : M → Dual R N` followed by the evaluation map
  `TauCeti.Module.Dual.baseChangeEvaluation`.
* `LinearMap.bijective_baseChangePairing_iff`: for `N` finite and projective, the extended pairing
  is bijective onto `Dual S (S ⊗[R] N)` if and only if the base change of `p : M → Dual R N` is
  bijective.
* `LinearMap.bijective_baseChangePairing`: if `p` is bijective onto `Dual R N` and `N` is finite
  and projective, then the extended pairing is bijective onto `Dual S (S ⊗[R] N)`.
* `LinearMap.ker_baseChangePairing_of_surjective`: the kernel of a surjective pairing with a
  finite projective second argument commutes with base change, even to a residue field.
* `LinearMap.tensorProduct_mk_injective_of_injective`: for a faithful algebra `S`, the map
  `m ↦ 1 ⊗ m` is injective on the nondegenerate side of a pairing.
* `LinearMap.isPerfPair_baseChangePairing`: the extension of a perfect pairing with a finite
  projective side is perfect; for a bilinear form this is the instance
  `LinearMap.BilinForm.isPerfPair_baseChange`.
* `LinearMap.bijective_baseChange₂`: if `p` identifies `M` with `N →ₗ[R] L` and `N` is finite and
  projective, then the extended bilinear map identifies `S ⊗[R] M` with
  `S ⊗[R] N →ₗ[S] S ⊗[R] L`.
* `LinearMap.BilinForm.orthogonal_baseChange`: for a perfect form on a finite projective
  module, taking the orthogonal complement of a direct summand commutes with base change.
-/

public section

open Module TensorProduct TauCeti.Module.Dual

namespace LinearMap

section Semiring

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

/-- Extending scalars commutes with precomposing a pairing with linear maps on both sides. -/
theorem baseChangePairing_compl₁₂ {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) :
    (p.compl₁₂ f g).baseChangePairing S =
      (p.baseChangePairing S).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- Extending scalars of a scalar multiple of a pairing multiplies by the image of the scalar. -/
@[simp]
theorem baseChangePairing_smul (c : R) :
    (c • p).baseChangePairing S = algebraMap R S c • p.baseChangePairing S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp only [baseChangePairing_tmul_tmul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  ring

/-- If `p` is injective on the left and `algebraMap R S` is injective, then so is `m ↦ 1 ⊗ m`:
the extended pairing sends `(1 ⊗ m, 1 ⊗ n)` to the image of `p m n`. -/
theorem tensorProduct_mk_injective_of_injective [FaithfulSMul R S] (hp : Function.Injective p) :
    Function.Injective (TensorProduct.mk R S M 1) := by
  refine fun m m' h ↦ hp (LinearMap.ext fun n ↦ FaithfulSMul.algebraMap_injective R S ?_)
  simpa using congr($(congrArg (p.baseChangePairing S) h) (1 ⊗ₜ n))

/-- On the `M`-side, the extended pairing is the base change of `p`, viewed as a map into
`Dual R N`, followed by the evaluation map from `S ⊗[R] Dual R N` to `Dual S (S ⊗[R] N)`. -/
theorem baseChangePairing_eq_baseChangeEvaluation_comp :
    p.baseChangePairing S =
      TauCeti.Module.Dual.baseChangeEvaluation ∘ₗ p.baseChange S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- For `N` finite and projective, the extended pairing is bijective onto `Dual S (S ⊗[R] N)` if and
only if the base change of `p`, viewed as a map into `Dual R N`, is bijective. -/
theorem bijective_baseChangePairing_iff [Projective R N] [Module.Finite R N] :
    Function.Bijective (p.baseChangePairing S) ↔ Function.Bijective (p.baseChange S) := by
  rw [baseChangePairing_eq_baseChangeEvaluation_comp, ← baseChangeEvaluationEquiv_toLinearMap,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective]

/-- If `p` identifies `M` with `Dual R N` and `N` is finite and projective, then the extended
pairing identifies `S ⊗[R] M` with `Dual S (S ⊗[R] N)`. -/
theorem bijective_baseChangePairing [Projective R N] [Module.Finite R N]
    (hp : Function.Bijective p) : Function.Bijective (p.baseChangePairing S) := by
  rw [bijective_baseChangePairing_iff]
  exact ((LinearEquiv.ofBijective p hp).baseChange R S _ _).bijective

/-- **Extension of scalars preserves perfect pairings.** If `p` is perfect and `N` is finite and
projective, then the extended pairing of `S ⊗[R] M` with `S ⊗[R] N` is perfect over `S`. (The module
`M` is then finite and projective too, being isomorphic to `Dual R N`.) -/
instance isPerfPair_baseChangePairing [p.IsPerfPair] [Projective R N] [Module.Finite R N] :
    (p.baseChangePairing S).IsPerfPair := by
  have : Projective R M := .of_equiv p.toPerfPair.symm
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

/-- **Extension of scalars preserves perfect bilinear forms** on a finite projective module. -/
instance BilinForm.isPerfPair_baseChange (B : LinearMap.BilinForm R M) [B.IsPerfPair]
    [Projective R M] [Module.Finite R M] : (B.baseChange S).IsPerfPair := by
  rw [BilinForm.baseChange_eq_baseChangePairing]
  infer_instance

section ModuleValued

variable {L : Type*} [AddCommMonoid L] [Module R L]

/-- The extension of scalars of a bilinear map `p : M × N → L` along an `R`-algebra `S`: the
`S`-bilinear map from `S ⊗[R] M` and `S ⊗[R] N` to `S ⊗[R] L` sending `(a ⊗ m, b ⊗ n)` to
`(a * b) ⊗ p m n`. For `M = N` it is Mathlib's `LinearMap.BilinMap.baseChange`. -/
noncomputable def baseChange₂ (p : M →ₗ[R] N →ₗ[R] L) :
    S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S ⊗[R] L :=
  (baseChangeHom R S N L ∘ₗ p).liftBaseChange S

@[simp]
theorem baseChange₂_tmul_tmul (p : M →ₗ[R] N →ₗ[R] L) (a b : S) (m : M) (n : N) :
    p.baseChange₂ S (a ⊗ₜ m) (b ⊗ₜ n) = (a * b) ⊗ₜ p m n := by
  simp [baseChange₂, TensorProduct.smul_tmul']

/-- Extending scalars commutes with swapping the two sides of a bilinear map. -/
theorem flip_baseChange₂ (p : M →ₗ[R] N →ₗ[R] L) :
    (p.baseChange₂ S).flip = p.flip.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [mul_comm]

/-- Extending scalars commutes with precomposing a bilinear map with linear maps on both sides. -/
theorem baseChange₂_compl₁₂ {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (p : M →ₗ[R] N →ₗ[R] L) (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) :
    (p.compl₁₂ f g).baseChange₂ S =
      (p.baseChange₂ S).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- Linear maps which are adjoint for two bilinear maps stay adjoint after extension of scalars. -/
theorem baseChange₂_baseChange_left {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] {p : M' →ₗ[R] N' →ₗ[R] L} {q : M →ₗ[R] N →ₗ[R] L}
    {f : M →ₗ[R] M'} {g : N' →ₗ[R] N} (h : ∀ m n, p (f m) n = q m (g n))
    (x : S ⊗[R] M) (y : S ⊗[R] N') :
    p.baseChange₂ S (f.baseChange S x) y = q.baseChange₂ S x (g.baseChange S y) := by
  have h' : p.compl₁₂ f .id = q.compl₁₂ .id g := by
    ext m n
    exact h m n
  simpa [baseChange₂_compl₁₂] using congr($(congrArg (baseChange₂ S) h') x y)

/-- When the two sides agree, the extended bilinear map is Mathlib's. -/
theorem BilinMap.baseChange_eq_baseChange₂ (p : LinearMap.BilinMap R M L) :
    p.baseChange S = p.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- For a pairing with values in `R`, the extended bilinear map is the extended pairing, up to the
identification `S ⊗[R] R ≃ S`. -/
theorem baseChange₂_compr₂_rid :
    (p.baseChange₂ S).compr₂ (AlgebraTensorModule.rid R S S).toLinearMap =
      p.baseChangePairing S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp [Algebra.smul_def, mul_comm]

/-- If `p` identifies `M` with the linear maps `N → L` and `N` is finite and projective, then the
extended bilinear map identifies `S ⊗[R] M` with the linear maps `S ⊗[R] N → S ⊗[R] L`. -/
theorem bijective_baseChange₂ {p : M →ₗ[R] N →ₗ[R] L} [Projective R N] [Module.Finite R N]
    (hp : Function.Bijective p) : Function.Bijective (p.baseChange₂ S) := by
  have h : p.baseChange₂ S = (isBaseChange_baseChangeHom R S N L).equiv.toLinearMap ∘ₗ
      ((LinearEquiv.ofBijective p hp).baseChange R S _ _).toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
    simp [baseChange₂, IsBaseChange.equiv_tmul]
  rw [h, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

end ModuleValued

end Semiring

variable {R M N : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If every functional on the finite projective module `N` is represented by pairing with an
element of `M`, the left kernel commutes with arbitrary scalar extension. -/
theorem ker_baseChangePairing_of_surjective [Module.Finite R N] [Projective R N]
    (p : M →ₗ[R] N →ₗ[R] R) (hp : Function.Surjective p) :
    ker (p.baseChangePairing S) = (ker p).baseChange S := by
  rw [baseChangePairing_eq_baseChangeEvaluation_comp, ← baseChangeEvaluationEquiv_toLinearMap,
    LinearEquiv.ker_comp, ker_baseChange_of_surjective S p hp]

/-- The orthogonal complement of a finite projective submodule commutes with any base
change if every functional on the submodule is represented by pairing on the right. -/
theorem BilinForm.orthogonal_baseChange_of_surjective (B : LinearMap.BilinForm R M)
    (L : Submodule R M) [Module.Finite R L] [Projective R L]
    (hs : Function.Surjective (L.dualRestrict ∘ₗ LinearMap.flip B)) :
    (B.baseChange S).orthogonal (L.baseChange S) = (B.orthogonal L).baseChange S := by
  have h : LinearMap.flip (B.baseChange S ∘ₗ L.subtype.baseChange S) =
      (L.dualRestrict ∘ₗ LinearMap.flip B).baseChangePairing S := by
    ext x y
    simp [Algebra.smul_def]
  -- Take the kernel of the extended adjoint to `L`, not of the ambient pairing.
  rw [← BilinForm.ker_dualRestrict_comp_flip B L, ← ker_baseChangePairing_of_surjective S _ hs]
  rw [BilinForm.orthogonal, Submodule.baseChange, range_eq_map, Submodule.orthogonalBilin_map,
    Submodule.orthogonalBilin_top_eq_ker, h]

/-- The orthogonal complement of a direct summand for a perfect form on a finite projective
module commutes with arbitrary scalar extension. -/
theorem BilinForm.orthogonal_baseChange [Module.Finite R M] [Projective R M]
    (B : LinearMap.BilinForm R M) [B.IsPerfPair] {L : Submodule R M} (hL : IsComplemented L) :
    (B.baseChange S).orthogonal (L.baseChange S) = (B.orthogonal L).baseChange S := by
  obtain ⟨P, hP⟩ := hL
  have := Module.Finite.of_isCompl hP
  have := Projective.of_isCompl hP
  exact B.orthogonal_baseChange_of_surjective S L <|
    (Submodule.dualRestrict_surjective_of_isComplemented ⟨P, hP⟩).comp
      (IsPerfPair.bijective_right B).surjective

end LinearMap
