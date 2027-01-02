/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Base change of bilinear maps along algebra maps

The scalar extension `LinearMap.BilinMap.baseChange S C` of an `R`-bilinear map `C` is natural in
the commutative `R`-algebra `S`: an `R`-algebra map `φ : S →ₐ[R] T` intertwines the base changes
to `S` and to `T`. It is also natural in the modules: it commutes with precomposition by linear
maps of the arguments and with postcomposition by a linear map of the target.

For a bilinear map `p : M →ₗ[R] N →ₗ[R] L` on two different modules, the scalar extension is
`LinearMap.baseChange₂ S p`, with values in `S ⊗[R] L`.

An `R`-bilinear map `C` with values in an `A`-module `N` also has an `A`-bilinear extension
`LinearMap.BilinMap.liftBaseChange A C : BilinMap A (A ⊗[R] M) N`, the bilinear analogue of
`LinearMap.liftBaseChange`. For `R = ℝ` and `A = ℂ` it is the complex-bilinear extension to the
complexification `ℂ ⊗[ℝ] M` of a real bilinear map with values in a complex vector space.

## Main declarations

* `LinearMap.rTensor_baseChange₂_apply` and `LinearMap.BilinMap.rTensor_baseChange_apply`: the
  base change of a bilinear map commutes with algebra maps between scalar algebras.
* `LinearMap.BilinMap.baseChange_compl₁₂` and `LinearMap.BilinMap.baseChange_compr₂`: the base
  change of a bilinear map commutes with precomposition and postcomposition by linear maps.
* `LinearMap.BilinMap.baseChange_one_tmul` and `LinearMap.BilinMap.baseChange_tmul_one`: with one
  argument of the form `1 ⊗ x`, the base change of a bilinear map is the base change of a linear
  map.
* `LinearMap.BilinMap.baseChange_mul`: the base change of the multiplication of an `R`-algebra
  `B` is the multiplication of `S ⊗[R] B`.
* `LinearMap.IsAlt.baseChange`: the base change of an alternating bilinear map is alternating.
* `LinearMap.BilinMap.liftBaseChange`: the `A`-bilinear extension of an `R`-bilinear map with
  values in an `A`-module, characterized by `LinearMap.BilinMap.eq_liftBaseChange_iff`.
* `LinearMap.liftBaseChange_tensorMap`: an `F`-algebra endomorphism `φ` of `B` and `F`-linear
  endomorphisms intertwined by `Φ` induce tensor maps intertwined by the scalar extension of `Φ`.
* `LinearMap.liftBaseChange_baseChange_adjoint`: adjoint endomorphisms under an `F`-bilinear map
  remain adjoint after scalar extension to `B`.
* `LinearMap.eq_zero_of_forall_liftBaseChange_one_tmul_eq_zero`: over a commutative semiring `F`
  with `Module.Projective F B`, the `B`-bilinear scalar extension of a left-nondegenerate
  `F`-bilinear map is left-nondegenerate on `B ⊗[F] V₁` even when tested only against `1 ⊗ₜ[F] v₂`.
* `LinearMap.baseChange₂`: the base change of a bilinear map on two different modules. It commutes
  with swapping the sides (`LinearMap.flip_baseChange₂`), with precomposition
  (`LinearMap.baseChange₂_compl₁₂`), with postcomposition (`LinearMap.baseChange₂_compr₂`) and with
  negation (`LinearMap.baseChange₂_neg_apply`), and agrees with Mathlib's when the sides are equal
  (`LinearMap.BilinMap.baseChange_eq_baseChange₂`).
* `LinearMap.baseChange₂_baseChange_adjoint`: adjoint linear maps between different modules remain
  adjoint after base change.
* `LinearMap.baseChange₂_baseChange₂_apply`: base change is transitive in towers of algebras.
-/

public section

open TensorProduct
open LinearMap (BilinMap)

namespace LinearMap

variable {R : Type*} [CommSemiring R]
variable {M P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
variable {M' P' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommMonoid P'] [Module R P']

/-- The base change of a bilinear map commutes with precomposition by linear maps of its
arguments. -/
theorem BilinMap.baseChange_compl₁₂ (C : BilinMap R M P) (f g : M' →ₗ[R] M) (S : Type*)
    [CommSemiring S] [Algebra R S] :
    BilinMap.baseChange S (C.compl₁₂ f g) =
      (BilinMap.baseChange S C).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t n => simp

/-- The base change of a bilinear map commutes with postcomposition by a linear map of its
target. -/
theorem BilinMap.baseChange_compr₂ (C : BilinMap R M P) (h : P →ₗ[R] P') (S : Type*)
    [CommSemiring S] [Algebra R S] :
    BilinMap.baseChange S (C.compr₂ h) = (BilinMap.baseChange S C).compr₂ (h.baseChange S) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t n => simp

/-- With first argument `1 ⊗ x`, the base change of a bilinear map is the base change of the
linear map `C x`. -/
theorem BilinMap.baseChange_one_tmul (C : BilinMap R M P) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : M) (z : S ⊗[R] M) :
    BilinMap.baseChange S C (1 ⊗ₜ x) z = (C x).baseChange S z := by
  induction z using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul t n => simp

/-- With second argument `1 ⊗ y`, the base change of a bilinear map is the base change of the
linear map `C.flip y`. -/
theorem BilinMap.baseChange_tmul_one (C : BilinMap R M P) (S : Type*) [CommSemiring S]
    [Algebra R S] (y : M) (z : S ⊗[R] M) :
    BilinMap.baseChange S C z (1 ⊗ₜ y) = (C.flip y).baseChange S z := by
  induction z using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m => simp

/-- The base change of the multiplication of an `R`-algebra `B` is the multiplication of
`S ⊗[R] B`. -/
@[simp]
theorem BilinMap.baseChange_mul {B : Type*} [Semiring B] [Algebra R B] (S : Type*)
    [CommSemiring S] [Algebra R S] (x y : S ⊗[R] B) :
    BilinMap.baseChange S (LinearMap.mul R B) x y = x * y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [LinearMap.add_apply, hx, hx', map_add, add_mul]
  | tmul s b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
    | tmul t c => simp

/-- **The base change of an alternating bilinear map is alternating**, with values in any module:
`C x x = 0` for all `x` implies `C_S z z = 0` for all `z ∈ S ⊗[R] M`. -/
theorem IsAlt.baseChange {C : BilinMap R M P} (hC : C.IsAlt) (S : Type*) [CommSemiring S]
    [Algebra R S] : (BilinMap.baseChange S C).IsAlt :=
  BilinMap.tmul_isAlt mul_comm hC

section LiftBaseChange

variable {A N : Type*} [CommSemiring A] [Algebra R A] [AddCommMonoid N] [Module R N] [Module A N]
  [IsScalarTower R A N]

variable (A) in
/-- The `A`-bilinear extension `A ⊗[R] M → A ⊗[R] M → N` of an `R`-bilinear map `C` with values in
an `A`-module `N`: the base change of `C` followed by the action map `A ⊗[R] N → N`. This is the
bilinear analogue of `LinearMap.liftBaseChange`. -/
noncomputable def BilinMap.liftBaseChange (C : BilinMap R M N) : BilinMap A (A ⊗[R] M) N :=
  (BilinMap.baseChange A C).compr₂ (LinearMap.liftBaseChange A LinearMap.id)

@[simp]
theorem BilinMap.liftBaseChange_tmul (C : BilinMap R M N) (a b : A) (m n : M) :
    BilinMap.liftBaseChange A C (a ⊗ₜ m) (b ⊗ₜ n) = (a * b) • C m n := by
  simp [BilinMap.liftBaseChange]

/-- An `A`-bilinear map on `A ⊗[R] M` is the extension of an `R`-bilinear map `C` exactly when it
agrees with `C` on the vectors `1 ⊗ m`. -/
theorem BilinMap.eq_liftBaseChange_iff {B : BilinMap A (A ⊗[R] M) N} {C : BilinMap R M N} :
    B = BilinMap.liftBaseChange A C ↔ ∀ m n, B (1 ⊗ₜ m) (1 ⊗ₜ n) = C m n := by
  refine ⟨fun h m n ↦ by simp [h], fun h ↦ ?_⟩
  ext m n
  simp [h]

end LiftBaseChange


section ScalarExtension

variable {F B V₁ V₂ V₃ : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V₁] [Module F V₁] [AddCommMonoid V₂] [Module F V₂]
  [AddCommMonoid V₃] [Module F V₃]

/-- If `f₁`, `f₂`, `f₃` are intertwined by an `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` and
`φ : B →ₐ[F] B` is an `F`-algebra endomorphism, then `φ ⊗ f₁`, `φ ⊗ f₂`, and `φ ⊗ f₃` are
intertwined by the `B`-bilinear scalar extension
`(LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B`. -/
theorem liftBaseChange_tensorMap (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (φ : B →ₐ[F] B)
    (f₁ : Module.End F V₁) (f₂ : Module.End F V₂) (f₃ : Module.End F V₃)
    (hf : ∀ v₁ v₂, Φ (f₁ v₁) (f₂ v₂) = f₃ (Φ v₁ v₂)) (u : B ⊗[F] V₁) (v : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (TensorProduct.map φ.toLinearMap f₁ u) (TensorProduct.map φ.toLinearMap f₂ v) =
      TensorProduct.map φ.toLinearMap f₃
        ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B u v) := by
  induction u using TensorProduct.inductionOn with
  | tmul b₁ v₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₂ v₂ =>
      simp [smul_tmul', hf]
    | add _ _ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
  | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]

/-- If `f₁ : Module.End F V₁` and `f₂ : Module.End F V₂` are adjoint under an `F`-bilinear map
`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃`, then `f₁.baseChange B` and `f₂.baseChange B` are adjoint under the
`B`-bilinear scalar extension `(LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B`. -/
theorem liftBaseChange_baseChange_adjoint (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (f₁ : Module.End F V₁) (f₂ : Module.End F V₂)
    (hf : ∀ v₁ v₂, Φ (f₁ v₁) v₂ = Φ v₁ (f₂ v₂)) (u : B ⊗[F] V₁) (v : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (f₁.baseChange B u) v =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B u (f₂.baseChange B v) := by
  induction u using TensorProduct.inductionOn with
  | tmul b₁ v₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₂ v₂ =>
      simp [smul_tmul', hf]
    | add _ _ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
  | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]

/-- Over a commutative semiring `F` with `B` projective over `F`, the `B`-bilinear scalar extension
of a left-nondegenerate `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is left-nondegenerate on
`B ⊗[F] V₁`, even when tested only against elements of the form `1 ⊗ₜ[F] v₂`. -/
theorem eq_zero_of_forall_liftBaseChange_one_tmul_eq_zero [Module.Projective F B]
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0) {x : B ⊗[F] V₁}
    (hx : ∀ v₂ : V₂, (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x (1 ⊗ₜ[F] v₂) = 0) :
    x = 0 := by
  apply (TensorProduct.comm F B V₁).injective
  rw [map_zero]
  refine TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero (fun v₂ ↦ Φ.flip v₂) hΦ _ fun v₂ ↦ ?_
  have hcomm (z : B ⊗[F] V₁) :
      (Φ.flip v₂).rTensor B (TensorProduct.comm F B V₁ z) =
        TensorProduct.comm F B V₃
          ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B z (1 ⊗ₜ[F] v₂)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a v₁ =>
      simp [smul_tmul']
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
  rw [hcomm x, hx v₂, map_zero]

end ScalarExtension

section BaseChange₂

variable (S : Type*) [CommSemiring S] [Algebra R S]
variable {N N' L L' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
  [AddCommMonoid L] [Module R L] [AddCommMonoid L'] [Module R L']

/-- The extension of scalars of a bilinear map `p : M × N → L` along an `R`-algebra `S`: the
`S`-bilinear map from `S ⊗[R] M` and `S ⊗[R] N` to `S ⊗[R] L` sending `(a ⊗ m, b ⊗ n)` to
`(a * b) ⊗ p m n`. Mathlib's `LinearMap.BilinMap.baseChange` is the case `M = N`
(`LinearMap.BilinMap.baseChange_eq_baseChange₂`). -/
noncomputable def baseChange₂ (p : M →ₗ[R] N →ₗ[R] L) :
    S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S ⊗[R] L :=
  (baseChangeHom R S N L ∘ₗ p).liftBaseChange S

@[simp]
theorem baseChange₂_tmul_tmul (p : M →ₗ[R] N →ₗ[R] L) (a b : S) (m : M) (n : N) :
    p.baseChange₂ S (a ⊗ₜ m) (b ⊗ₜ n) = (a * b) ⊗ₜ p m n := by
  simp [baseChange₂, TensorProduct.smul_tmul']

/-- Fixing the first argument of an extended bilinear map at `1 ⊗ m` gives the scalar
extension of the linear map obtained by fixing the original argument at `m`. -/
@[simp]
theorem baseChange₂_one_tmul (p : M →ₗ[R] N →ₗ[R] L) (m : M) :
    p.baseChange₂ S (1 ⊗ₜ[R] m) = (p m).baseChange S := by
  ext n
  simp

/-- When the two sides agree, the extended bilinear map is Mathlib's. -/
theorem BilinMap.baseChange_eq_baseChange₂ (p : BilinMap R M L) :
    BilinMap.baseChange S p = p.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

variable {S} in
/-- Scalar extension of a bilinear map on two modules is natural in the scalar algebra. -/
theorem rTensor_baseChange₂_apply (p : M →ₗ[R] N →ₗ[R] L) {T : Type*} [CommSemiring T]
    [Algebra R T] (φ : S →ₐ[R] T) (x : S ⊗[R] M) (y : S ⊗[R] N) :
    φ.toLinearMap.rTensor L (p.baseChange₂ S x y) =
      p.baseChange₂ T (φ.toLinearMap.rTensor M x) (φ.toLinearMap.rTensor N y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t n => simp

/-- The base change of a bilinear map commutes with an algebra map `φ : S →ₐ[R] T` between scalar
algebras: `φ (C_S x y) = C_T (φ x) (φ y)`. -/
theorem BilinMap.rTensor_baseChange_apply (C : BilinMap R M P) {S T : Type*} [CommSemiring S]
    [Algebra R S] [CommSemiring T] [Algebra R T] (φ : S →ₐ[R] T) (x y : S ⊗[R] M) :
    φ.toLinearMap.rTensor P (BilinMap.baseChange S C x y) =
      BilinMap.baseChange T C (φ.toLinearMap.rTensor M x) (φ.toLinearMap.rTensor M y) := by
  rw [BilinMap.baseChange_eq_baseChange₂, BilinMap.baseChange_eq_baseChange₂]
  exact C.rTensor_baseChange₂_apply φ x y

/-- Extending scalars commutes with swapping the two sides of a bilinear map. -/
theorem flip_baseChange₂ (p : M →ₗ[R] N →ₗ[R] L) :
    (p.baseChange₂ S).flip = p.flip.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [mul_comm]

/-- Fixing the second argument at `1 ⊗ n` evaluates the scalar extension of `p.flip n`. -/
@[simp]
theorem baseChange₂_tmul_one (p : M →ₗ[R] N →ₗ[R] L) (n : N) (z : S ⊗[R] M) :
    p.baseChange₂ S z (1 ⊗ₜ[R] n) = (p.flip n).baseChange S z := by
  rw [← LinearMap.flip_apply, flip_baseChange₂, baseChange₂_one_tmul]

/-- Extending scalars commutes with precomposing a bilinear map with linear maps on both sides. -/
theorem baseChange₂_compl₁₂ (p : M →ₗ[R] N →ₗ[R] L) (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) :
    (p.compl₁₂ f g).baseChange₂ S =
      (p.baseChange₂ S).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- Extending scalars commutes with postcomposing a bilinear map with a linear map. -/
theorem baseChange₂_compr₂ (p : M →ₗ[R] N →ₗ[R] L) (h : L →ₗ[R] L') :
    (p.compr₂ h).baseChange₂ S = (p.baseChange₂ S).compr₂ (h.baseChange S) := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- Extending scalars commutes with negation of a bilinear map, evaluated at a first argument. -/
@[simp]
theorem baseChange₂_neg_apply {R M N L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] (S : Type*) [CommRing S]
    [Algebra R S] (p : M →ₗ[R] N →ₗ[R] L) (x : S ⊗[R] M) :
    (-p).baseChange₂ S x = -p.baseChange₂ S x := by
  -- The first argument is fixed because instance search finds no `Neg` instance on the type
  -- `S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S ⊗[R] L`.
  induction x using TensorProduct.inductionOn with
  | tmul a m => exact TensorProduct.AlgebraTensorModule.ext fun b n ↦ by simp [tmul_neg]
  | add x y hx hy => exact LinearMap.ext fun z ↦ by simp [hx, hy, add_comm]

/-- Linear maps which are adjoint for two bilinear maps stay adjoint after extension of scalars. -/
theorem baseChange₂_baseChange_adjoint {p : M' →ₗ[R] N' →ₗ[R] L} {q : M →ₗ[R] N →ₗ[R] L}
    {f : M →ₗ[R] M'} {g : N' →ₗ[R] N} (h : ∀ m n, p (f m) n = q m (g n))
    (x : S ⊗[R] M) (y : S ⊗[R] N') :
    p.baseChange₂ S (f.baseChange S x) y = q.baseChange₂ S x (g.baseChange S y) := by
  have h' : p.compl₁₂ f .id = q.compl₁₂ .id g := by
    ext m n
    exact h m n
  simpa [baseChange₂_compl₁₂] using congr($(congrArg (baseChange₂ S) h') x y)

/-- **Transitivity of extension of scalars**: along a tower `R → S → T`, extending the scalars of
`p` in two steps is extending them to `T` at once, under the identifications
`T ⊗[S] (S ⊗[R] M) ≃ T ⊗[R] M`. -/
theorem baseChange₂_baseChange₂_apply {T : Type*} [CommSemiring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (p : M →ₗ[R] N →ₗ[R] L) (x : T ⊗[S] (S ⊗[R] M))
    (y : T ⊗[S] (S ⊗[R] N)) :
    AlgebraTensorModule.cancelBaseChange R S T T L ((p.baseChange₂ S).baseChange₂ T x y) =
      p.baseChange₂ T (AlgebraTensorModule.cancelBaseChange R S T T M x)
        (AlgebraTensorModule.cancelBaseChange R S T T N y) := by
  have h : ((p.baseChange₂ S).baseChange₂ T).compr₂
      (AlgebraTensorModule.cancelBaseChange R S T T L).toLinearMap =
        (p.baseChange₂ T).compl₁₂ (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap
          (AlgebraTensorModule.cancelBaseChange R S T T N).toLinearMap := by
    ext
    simp
  exact LinearMap.congr_fun₂ h x y

end BaseChange₂

end LinearMap
