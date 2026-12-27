/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Base change of bilinear maps along algebra maps

The scalar extension `LinearMap.BilinMap.baseChange S C` of an `R`-bilinear map `C` is natural in
the commutative `R`-algebra `S`: an `R`-algebra map `φ : S →ₐ[R] T` intertwines the base changes
to `S` and to `T`. It is also natural in the modules: it commutes with precomposition by linear
maps of the arguments and with postcomposition by a linear map of the target.

For a bilinear map `p : M →ₗ[R] N →ₗ[R] L` whose two sides may differ, the scalar extension is
`LinearMap.baseChange₂ S p`. It agrees with `LinearMap.BilinMap.baseChange S p` when `M = N`.

An `R`-bilinear map `C` with values in an `A`-module `N` also has an `A`-bilinear extension
`LinearMap.BilinMap.liftBaseChange A C : BilinMap A (A ⊗[R] M) N`, the bilinear analogue of
`LinearMap.liftBaseChange`. For `R = ℝ` and `A = ℂ` it is the complex-bilinear extension to the
complexification `ℂ ⊗[ℝ] M` of a real bilinear map with values in a complex vector space.

## Main declarations

* `LinearMap.baseChange₂`: the base change of a bilinear map on two different modules. It commutes
  with swapping the sides (`LinearMap.flip_baseChange₂`), with precomposition
  (`LinearMap.baseChange₂_compl₁₂`) and with postcomposition (`LinearMap.baseChange₂_compr₂`), and
  agrees with Mathlib's when the sides are equal (`LinearMap.BilinMap.baseChange_eq_baseChange₂`,
  `LinearMap.BilinForm.baseChange_eq_compr₂_baseChange₂`).
* `LinearMap.baseChange₂_baseChange₂_apply`: it is transitive in towers of algebras.
* `LinearMap.baseChange₂_tmul` and `LinearMap.baseChange₂_apply_tmul`: with one argument a pure
  tensor, it is a multiple of the base change of a linear map.
* `LinearMap.baseChange₂_add`, `LinearMap.baseChange₂_smul`, `LinearMap.baseChange₂_neg_apply`: it
  is linear in the bilinear map.
* `LinearMap.baseChange₂_tensorMap`: linear maps which carry one bilinear map to another, tensored
  with a map of algebras, carry the scalar extension of the first to that of the second.
* `LinearMap.baseChange₂_baseChange_left`: adjoint linear maps remain adjoint after base change.
* `LinearMap.BilinMap.rTensor_baseChange_apply`: the base change of a bilinear map commutes with
  algebra maps between scalar algebras.
* `LinearMap.BilinMap.baseChange_compl₁₂` and `LinearMap.BilinMap.baseChange_compr₂`: the base
  change of a bilinear map commutes with precomposition and postcomposition by linear maps.
* `LinearMap.BilinMap.baseChange_one_tmul` and `LinearMap.BilinMap.baseChange_tmul_one`: with one
  argument of the form `1 ⊗ x`, the base change of a bilinear map is the base change of a linear
  map.
* `LinearMap.BilinMap.baseChange_mul`: the base change of the multiplication of an `R`-algebra
  `B` is the multiplication of `S ⊗[R] B`.
* `LinearMap.BilinMap.liftBaseChange`: the `A`-bilinear extension of an `R`-bilinear map with
  values in an `A`-module, characterized by `LinearMap.BilinMap.eq_liftBaseChange_iff`.
* `LinearMap.eq_zero_of_forall_baseChange₂_one_tmul_eq_zero`: over a commutative semiring `F`
  with `Module.Projective F B`, the `B`-bilinear scalar extension of a left-nondegenerate
  `F`-bilinear map is left-nondegenerate on `B ⊗[F] V₁` even when tested only against `1 ⊗ₜ[F] v₂`.
-/

public section

open TensorProduct
open LinearMap (BilinMap)

namespace LinearMap

variable {R : Type*} [CommSemiring R]
variable {M P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
variable {M' P' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommMonoid P'] [Module R P']

section BaseChange₂

variable (S : Type*) [CommSemiring S] [Algebra R S]
variable {N N' L L' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
  [AddCommMonoid L] [Module R L] [AddCommMonoid L'] [Module R L']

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

/-- With first argument `a ⊗ m`, the extension of scalars of `p` is `a` times that of the linear
map `p m`. -/
theorem baseChange₂_tmul (p : M →ₗ[R] N →ₗ[R] L) (a : S) (m : M) :
    p.baseChange₂ S (a ⊗ₜ m) = a • (p m).baseChange S := by
  simp [baseChange₂]

@[simp]
theorem baseChange₂_zero : (0 : M →ₗ[R] N →ₗ[R] L).baseChange₂ S = 0 := by
  simp [baseChange₂]

@[simp]
theorem baseChange₂_add (p q : M →ₗ[R] N →ₗ[R] L) :
    (p + q).baseChange₂ S = p.baseChange₂ S + q.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [baseChange₂_tmul, LinearMap.baseChange_add]

@[simp]
theorem baseChange₂_smul (r : R) (p : M →ₗ[R] N →ₗ[R] L) :
    (r • p).baseChange₂ S = r • p.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [baseChange₂_tmul, LinearMap.baseChange_smul, smul_comm a r]

/-- Extending scalars commutes with negation. This is stated with a fixed first argument, because
`-p.baseChange₂ S` does not elaborate: instance search finds a `Neg` instance on
`S ⊗[R] N →ₗ[S] S ⊗[R] L`, but none on the type `S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S ⊗[R] L` of the
bilinear map itself. -/
@[simp]
theorem baseChange₂_neg_apply {R M N L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] (S : Type*) [CommRing S]
    [Algebra R S] (p : M →ₗ[R] N →ₗ[R] L) (x : S ⊗[R] M) :
    (-p).baseChange₂ S x = -p.baseChange₂ S x := by
  refine LinearMap.ext fun y ↦ ?_
  rw [LinearMap.neg_apply, eq_neg_iff_add_eq_zero, ← LinearMap.add_apply, ← LinearMap.add_apply,
    ← baseChange₂_add, neg_add_cancel, baseChange₂_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Extending scalars commutes with swapping the two sides of a bilinear map. -/
theorem flip_baseChange₂ (p : M →ₗ[R] N →ₗ[R] L) :
    (p.baseChange₂ S).flip = p.flip.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [mul_comm]

/-- With second argument `b ⊗ n`, the extension of scalars of `p` is `b` times that of the linear
map `m ↦ p m n`. -/
theorem baseChange₂_apply_tmul (p : M →ₗ[R] N →ₗ[R] L) (x : S ⊗[R] M) (b : S) (n : N) :
    p.baseChange₂ S x (b ⊗ₜ n) = b • (p.flip n).baseChange S x := by
  rw [← LinearMap.flip_apply, flip_baseChange₂, baseChange₂_tmul, LinearMap.smul_apply]

variable {S} in
/-- Let `f₁`, `f₂`, `f₃` be linear maps which carry a bilinear map `p` to a bilinear map `q`, and
let `φ : S →ₐ[R] T` be an algebra map. Then `φ ⊗ f₁`, `φ ⊗ f₂`, `φ ⊗ f₃` carry the extension of
scalars of `p` to `S` to the extension of scalars of `q` to `T`. -/
theorem baseChange₂_tensorMap {T : Type*} [CommSemiring T] [Algebra R T]
    {p : M →ₗ[R] N →ₗ[R] L} {q : M' →ₗ[R] N' →ₗ[R] L'} (φ : S →ₐ[R] T)
    (f₁ : M →ₗ[R] M') (f₂ : N →ₗ[R] N') (f₃ : L →ₗ[R] L')
    (h : ∀ m n, q (f₁ m) (f₂ n) = f₃ (p m n)) (x : S ⊗[R] M) (y : S ⊗[R] N) :
    q.baseChange₂ T (TensorProduct.map φ.toLinearMap f₁ x) (TensorProduct.map φ.toLinearMap f₂ y) =
      TensorProduct.map φ.toLinearMap f₃ (p.baseChange₂ S x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul b n => simp [h]
    | add _ _ hy hy' => simp only [map_add, hy, hy']
  | add _ _ hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

/-- Extending scalars commutes with postcomposing a bilinear map with a linear map. -/
theorem baseChange₂_compr₂ (p : M →ₗ[R] N →ₗ[R] L) (h : L →ₗ[R] L') :
    (p.compr₂ h).baseChange₂ S = (p.baseChange₂ S).compr₂ (h.baseChange S) :=
  LinearMap.ext₂ fun x y ↦ by
    simpa [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_def] using
      baseChange₂_tensorMap (q := p.compr₂ h) (.id R S) .id .id h (fun _ _ ↦ rfl) x y

/-- Extending scalars commutes with precomposing a bilinear map with linear maps on both sides. -/
theorem baseChange₂_compl₁₂ (p : M →ₗ[R] N →ₗ[R] L) (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) :
    (p.compl₁₂ f g).baseChange₂ S =
      (p.baseChange₂ S).compl₁₂ (f.baseChange S) (g.baseChange S) :=
  LinearMap.ext₂ fun x y ↦ by
    simpa [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_def] using
      (baseChange₂_tensorMap (p := p.compl₁₂ f g) (.id R S) f g .id (fun _ _ ↦ rfl) x y).symm

/-- Linear maps which are adjoint for two bilinear maps stay adjoint after extension of scalars. -/
theorem baseChange₂_baseChange_left {p : M' →ₗ[R] N' →ₗ[R] L} {q : M →ₗ[R] N →ₗ[R] L}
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

/-- When the two sides agree, the extended bilinear map is Mathlib's. -/
theorem BilinMap.baseChange_eq_baseChange₂ (p : BilinMap R M L) :
    p.baseChange S = p.baseChange₂ S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp

/-- For a bilinear form, Mathlib's extension of scalars is `LinearMap.baseChange₂` followed by the
identification `S ⊗[R] R ≃ S`. -/
theorem BilinForm.baseChange_eq_compr₂_baseChange₂ (B : LinearMap.BilinForm R M) :
    B.baseChange S = (B.baseChange₂ S).compr₂ (AlgebraTensorModule.rid R S S).toLinearMap := by
  ext
  simp

end BaseChange₂

/-- The base change of a bilinear map commutes with an algebra map `φ : S →ₐ[R] T` between scalar
algebras: `φ (C_S x y) = C_T (φ x) (φ y)`. -/
theorem BilinMap.rTensor_baseChange_apply (C : BilinMap R M P) {S T : Type*} [CommSemiring S]
    [Algebra R S] [CommSemiring T] [Algebra R T] (φ : S →ₐ[R] T) (x y : S ⊗[R] M) :
    φ.toLinearMap.rTensor P (BilinMap.baseChange S C x y) =
      BilinMap.baseChange T C (φ.toLinearMap.rTensor M x) (φ.toLinearMap.rTensor M y) := by
  simp only [baseChange_eq_baseChange₂, LinearMap.rTensor_def]
  exact (baseChange₂_tensorMap φ .id .id .id (fun _ _ ↦ rfl) x y).symm

/-- The base change of a bilinear map commutes with precomposition by linear maps of its
arguments. -/
theorem BilinMap.baseChange_compl₁₂ (C : BilinMap R M P) (f g : M' →ₗ[R] M) (S : Type*)
    [CommSemiring S] [Algebra R S] :
    BilinMap.baseChange S (C.compl₁₂ f g) =
      (BilinMap.baseChange S C).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  simp only [baseChange_eq_baseChange₂, baseChange₂_compl₁₂]

/-- The base change of a bilinear map commutes with postcomposition by a linear map of its
target. -/
theorem BilinMap.baseChange_compr₂ (C : BilinMap R M P) (h : P →ₗ[R] P') (S : Type*)
    [CommSemiring S] [Algebra R S] :
    BilinMap.baseChange S (C.compr₂ h) = (BilinMap.baseChange S C).compr₂ (h.baseChange S) := by
  simp only [baseChange_eq_baseChange₂, baseChange₂_compr₂]

/-- With first argument `1 ⊗ x`, the base change of a bilinear map is the base change of the
linear map `C x`. -/
theorem BilinMap.baseChange_one_tmul (C : BilinMap R M P) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : M) (z : S ⊗[R] M) :
    BilinMap.baseChange S C (1 ⊗ₜ x) z = (C x).baseChange S z := by
  rw [baseChange_eq_baseChange₂, baseChange₂_tmul, one_smul]

/-- With second argument `1 ⊗ y`, the base change of a bilinear map is the base change of the
linear map `C.flip y`. -/
theorem BilinMap.baseChange_tmul_one (C : BilinMap R M P) (S : Type*) [CommSemiring S]
    [Algebra R S] (y : M) (z : S ⊗[R] M) :
    BilinMap.baseChange S C z (1 ⊗ₜ y) = (C.flip y).baseChange S z := by
  rw [baseChange_eq_baseChange₂, baseChange₂_apply_tmul, one_smul]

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

/-- Over a commutative semiring `F` with `B` projective over `F`, the `B`-bilinear scalar extension
of a left-nondegenerate `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is left-nondegenerate on
`B ⊗[F] V₁`, even when tested only against elements of the form `1 ⊗ₜ[F] v₂`. -/
theorem eq_zero_of_forall_baseChange₂_one_tmul_eq_zero [Module.Projective F B]
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0) {x : B ⊗[F] V₁}
    (hx : ∀ v₂ : V₂, Φ.baseChange₂ B x (1 ⊗ₜ[F] v₂) = 0) : x = 0 := by
  apply (TensorProduct.comm F B V₁).injective
  rw [map_zero]
  refine TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero (fun v₂ ↦ Φ.flip v₂) hΦ _ fun v₂ ↦ ?_
  have h : (Φ.flip v₂).lTensor B x = 0 := by
    simpa only [baseChange₂_apply_tmul, one_smul, LinearMap.baseChange_eq_lTensor] using hx v₂
  rw [LinearMap.rTensor_comm, h, map_zero]

end ScalarExtension

end LinearMap
