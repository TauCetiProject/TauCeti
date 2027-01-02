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
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.TensorProduct.Hom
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

For a bilinear map `p : M →ₗ[R] N →ₗ[R] L` with values in a module `L`, the extension of scalars
`LinearMap.baseChange₂` takes values in `S ⊗[R] L`. For `L = R` it is the extended pairing, up to
the identification `S ⊗[R] R ≃ S` (`LinearMap.baseChangePairing_eq_compr₂_baseChange₂`). If `N` is
finite and projective and `p` identifies `M` with the module of linear maps `N → L`, the same holds
after extension of scalars.

## Main definitions

* `LinearMap.baseChangePairing`: the extension of scalars of a pairing along an `R`-algebra `S`.
* `LinearMap.baseChangeRightEquiv`: for a perfect pairing of `M` with a finite projective
  module `N`, the identification of `S ⊗[R] N` with the linear maps `M →ₗ[R] S`.

## Main results

* `LinearMap.baseChangePairing_tmul_tmul`: the extended pairing on pure tensors.
* `LinearMap.baseChangePairing_rTensor_rTensor`: the extended pairing is natural in the scalars.
* `LinearMap.baseChangePairing_eq_compr₂_baseChange₂`: the extended pairing in terms of
  `LinearMap.baseChange₂`.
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
* `LinearMap.BilinMap.bijective_baseChange`: the same for a bilinear map with values in a free
  module of rank one, such as the similitude line of a symplectic module, rather than in `R`.
* `LinearMap.bijective_baseChange₂_iff`: for `N` finite and projective, the extension of a bilinear
  map `p` with values in `L` is bijective onto `S ⊗[R] N →ₗ[S] S ⊗[R] L` if and only if the base
  change of `p : M → (N →ₗ[R] L)` is bijective.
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

/-- The extended pairing is the extension of scalars `LinearMap.baseChange₂` followed by the
identification `S ⊗[R] R ≃ S`. -/
theorem baseChangePairing_eq_compr₂_baseChange₂ : p.baseChangePairing S =
    (p.baseChange₂ S).compr₂ (AlgebraTensorModule.rid R S S).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp [Algebra.smul_def, mul_comm]

variable {S} in
/-- Extending a pairing along an algebra map sends its value on two tensors to the
value of the extended pairing on their images. -/
@[simp]
theorem baseChangePairing_rTensor_rTensor {T : Type*} [CommSemiring T] [Algebra R T]
    (f : S →ₐ[R] T) (x : S ⊗[R] M) (y : S ⊗[R] N) :
    p.baseChangePairing T (f.toLinearMap.rTensor M x) (f.toLinearMap.rTensor N y) =
      f (p.baseChangePairing S x y) := by
  simp only [baseChangePairing_eq_compr₂_baseChange₂, compr₂_apply, ← rTensor_baseChange₂_apply]
  -- The algebra tensor unitor has the same underlying map as the ordinary tensor unitor.
  exact f.toLinearMap.rid_rTensor_apply _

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

/-- For `N` finite and projective, the extended bilinear map is bijective onto the linear maps
`S ⊗[R] N → S ⊗[R] L` if and only if the base change of `p`, viewed as a map into the linear maps
`N → L`, is bijective. -/
theorem bijective_baseChange₂_iff {L : Type*} [AddCommMonoid L] [Module R L]
    (p : M →ₗ[R] N →ₗ[R] L) [Projective R N] [Module.Finite R N] :
    Function.Bijective (p.baseChange₂ S) ↔ Function.Bijective (p.baseChange S) := by
  have h : p.baseChange₂ S =
      (isBaseChange_baseChangeHom R S N L).equiv.toLinearMap ∘ₗ p.baseChange S := by
    refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
    refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
    simp [IsBaseChange.equiv_tmul, TensorProduct.smul_tmul']
  rw [h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective]

/-- If `p` identifies `M` with the linear maps `N → L` and `N` is finite and projective, then the
extended bilinear map identifies `S ⊗[R] M` with the linear maps `S ⊗[R] N → S ⊗[R] L`. -/
theorem bijective_baseChange₂ {L : Type*} [AddCommMonoid L] [Module R L]
    {p : M →ₗ[R] N →ₗ[R] L} [Projective R N] [Module.Finite R N] (hp : Function.Bijective p) :
    Function.Bijective (p.baseChange₂ S) := by
  rw [bijective_baseChange₂_iff]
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

/-- **The scalar extension of one side of a perfect pairing consists of the linear maps from the
other side to the new scalars.** For a perfect pairing `p` of `M` with a finite projective module
`N`, an element `t` of `S ⊗[R] N` corresponds to the map `x ↦ ⟨1 ⊗ x, t⟩`. -/
noncomputable def baseChangeRightEquiv [p.IsPerfPair] [Projective R N] [Module.Finite R N] :
    S ⊗[R] N ≃ₗ[S] (M →ₗ[R] S) :=
  have : Projective R M := .of_equiv p.toPerfPair.symm
  have : Module.Finite R M := .equiv p.toPerfPair.symm
  (p.flip.toPerfPair.baseChange R S _ _).trans baseChangeLinearMapEquiv

/-- The linear map given by `t` sends `x` to the extended pairing of `1 ⊗ x` with `t`. -/
@[simp]
theorem baseChangeRightEquiv_apply [p.IsPerfPair] [Projective R N] [Module.Finite R N]
    (t : S ⊗[R] N) (x : M) :
    p.baseChangeRightEquiv S t x = p.baseChangePairing S (1 ⊗ₜ x) t := by
  induction t with
  | tmul a y => simp [baseChangeRightEquiv]
  | add t t' ht ht' => rw [map_add, LinearMap.add_apply, ht, ht', map_add]

/-- The element of `S ⊗[R] N` that represents a linear map `f : M →ₗ[R] S` pairs with `1 ⊗ x` to
`f x`. -/
@[simp]
theorem baseChangePairing_baseChangeRightEquiv_symm_apply [p.IsPerfPair] [Projective R N]
    [Module.Finite R N] (f : M →ₗ[R] S) (x : M) :
    p.baseChangePairing S (1 ⊗ₜ x) ((p.baseChangeRightEquiv S).symm f) = f x := by
  rw [← baseChangeRightEquiv_apply, LinearEquiv.apply_symm_apply]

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

/-- **Extension of scalars preserves perfect bilinear maps into a line.** Let `C` be a bilinear map
on a finite projective module `M` with values in a free module `N` of rank one. If `C` identifies
`M` with `M →ₗ[R] N`, then its base change identifies `S ⊗[R] M` with
`S ⊗[R] M →ₗ[S] S ⊗[R] N`. -/
theorem BilinMap.bijective_baseChange [Projective R M] [Module.Finite R M]
    {C : LinearMap.BilinMap R M N} (hN : Nonempty (N ≃ₗ[R] R)) (hC : Function.Bijective C) :
    Function.Bijective (BilinMap.baseChange S C) := by
  obtain ⟨e⟩ := hN
  let E : S ⊗[R] N ≃ₗ[S] S :=
    (LinearEquiv.baseChange R S N R e).trans (TensorProduct.AlgebraTensorModule.rid R S S)
  have hp : Function.Bijective (C.compr₂ e.toLinearMap) := by
    convert (LinearEquiv.congrRight e).bijective.comp hC using 1
    ext x y
    simp
  have h : (C.compr₂ e.toLinearMap).baseChangePairing S =
      (BilinMap.baseChange S C).compr₂ E.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
    refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
    simp [E, Algebra.smul_def, mul_comm]
  rw [← EquivLike.comp_bijective _ (LinearEquiv.congrRight E)]
  convert bijective_baseChangePairing S _ hp using 1
  rw [h]
  ext x y
  simp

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
