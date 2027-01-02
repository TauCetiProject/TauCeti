/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Linear and semilinear maps of tensor products, and evaluating `Hom(M, P) ⊗ Q` at a point

The linear map `TensorProduct.lift f` induced by a bilinear map `f` commutes with scalar
multiplication in `f` (`TensorProduct.lift_smul`).

Exchanging the factors maps the image of `f ⊗ g` onto the image of `g ⊗ f`
(`TensorProduct.comm_mem_range_map_iff`). If `g` maps the image of `q` into the image of `q'`, then
`id ⊗ g` maps the image of `p ⊗ q` into the image of `p ⊗ q'`
(`TensorProduct.lTensor_mem_range_map`).

Tensor products of semilinear maps commute with the associator
(`TensorProduct.assoc_map_map`, the semilinear version of Mathlib's `TensorProduct.map_map_assoc`).
For a semilinear map `g : R → S`, the product `g ⊗ f` commutes with the left unitor up to the scalar
`g 1` (`TensorProduct.lid_map`).

For an `R`-algebra `S`, an `S`-linear map on the left factor of a tensor product over `R` commutes
with an `R`-linear map on the right factor
(`TensorProduct.AlgebraTensorModule.rTensor_comp_lTensor_comm`), and maps of `S`-modules that
compose to a scalar still do so after tensoring on the right with an `R`-module
(`TensorProduct.AlgebraTensorModule.rTensor_comp_rTensor_eq_smul_id`).

For an algebra `A` over `R` and `O` with compatible actions, for instance a tower `R → O → A`, the
projections `A ⊗[R] P → A ⊗[O] P` are natural in the `O`-module `P`
(`TensorProduct.mapOfCompatibleSMul_comp_baseChange_restrictScalars`).

The canonical map `TensorProduct.rTensorHomToHomRTensor : Hom(M, P) ⊗ Q → Hom(M, P ⊗ Q)` sends
`f ⊗ q` to `m ↦ f m ⊗ q`, for semilinear maps `f`. Evaluating its value at `m` is the same as
tensoring the evaluation map `f ↦ f m` with `Q`
(`TensorProduct.rTensorHomToHomRTensor_apply_eq_rTensor`).
Exchanging the tensor factors turns it into `TensorProduct.lTensorHomToHomLTensor`
(`TensorProduct.lTensorHomToHomLTensor_comm_apply`).
A map `F` of Hom spaces that commutes with evaluation, `F f m' = g (f m)`, is turned by
`F ⊗ 1` into `g ⊗ 1` on the values at `m` and `m'`
(`TensorProduct.rTensorHomToHomRTensor_rTensor_apply`), and evaluation commutes with maps of the
factor `Q` (`TensorProduct.rTensorHomToHomRTensor_lTensor_apply`). For linear maps, evaluation
`Hom(M, P) ⊗ M → P`, tensored with `Q`, sends `(x ⊗ m)` to the value of `x` at `m`
(`TensorProduct.rTensor_lift_id_rTensor_mk_flip`) and `(f ⊗ y)` to `(f ⊗ 1) y`
(`TensorProduct.rTensor_lift_id_rTensor_mk`). These identities let one compute with
elements of `Hom(M, P) ⊗ Q`, such as the values of a connection on a module of linear maps,
pointwise in `m`.

If an iterate of the tensor product `Φ ⊗ Ψ` of two semilinear endomorphisms multiplies
`∑ i, x i ⊗ e i` by a scalar, for a basis `e` whose members are eigenvectors of the iterate of `Ψ`,
then the coefficients `x i` satisfy the corresponding equations
(`TensorProduct.smul_iterate_apply_of_iterate_map_sum`).
-/

public section

open TensorProduct

namespace TensorProduct

/-- The linear map out of a tensor product induced by a scalar multiple `s • f` of a bilinear map
`f` is the scalar multiple by `s` of the one induced by `f`. -/
theorem lift_smul {R R₂ S M N P : Type*} [CommSemiring R] [CommSemiring R₂] {σ : R →+* R₂}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R₂ P]
    [Monoid S] [DistribMulAction S P] [SMulCommClass R₂ S P] (s : S) (f : M →ₛₗ[σ] N →ₛₗ[σ] P) :
    lift (s • f) = s • lift f :=
  TensorProduct.ext' fun m n ↦ by simp

/-- Exchanging the factors maps the image of `f ⊗ g` onto the image of `g ⊗ f`, for semilinear
maps `f` and `g`. -/
theorem comm_mem_range_map_iff {R S M M' N N' : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} [RingHomSurjective σ] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module S M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module S N']
    (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N') {t : M' ⊗[S] N'} :
    TensorProduct.comm S M' N' t ∈ LinearMap.range (map g f) ↔ t ∈ LinearMap.range (map f g) := by
  rw [LinearMap.mem_range, LinearMap.mem_range, (TensorProduct.comm R M N).surjective.exists]
  simp only [map_comm, EmbeddingLike.apply_eq_iff_eq]

/-- If `g` maps the image of `q` into the image of `q'`, then `id ⊗ g` maps the image of `p ⊗ q`
into the image of `p ⊗ q'`. -/
theorem lTensor_mem_range_map {R M M' N N' P P' : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N']
    [Module R N'] [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P'] {p : M →ₗ[R] M'}
    {q : N →ₗ[R] N'} {q' : P →ₗ[R] P'} {g : N' →ₗ[R] P'}
    (h : (LinearMap.range q).map g ≤ LinearMap.range q') {t : M' ⊗[R] N'}
    (ht : t ∈ LinearMap.range (map p q)) : g.lTensor M' t ∈ LinearMap.range (map p q') := by
  obtain ⟨t, rfl⟩ := ht
  rw [LinearMap.lTensor_map]
  exact range_map_mono le_rfl ((LinearMap.range_comp q g).trans_le h) (LinearMap.mem_range_self _ t)

variable {R R' S M M' P P' Q : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring S]
  {σ : R →+* S} {σ' : R' →+* S} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R' M'] [AddCommMonoid P] [Module S P] [AddCommMonoid P'] [Module S P']
  [AddCommMonoid Q] [Module S Q]

/-- The associator commutes with tensor products of semilinear maps. For linear maps this is
`TensorProduct.map_map_assoc`. -/
theorem assoc_map_map {M₁ M₂ M₃ P₁ P₂ P₃ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid P₁]
    [Module S P₁] [AddCommMonoid P₂] [Module S P₂] [AddCommMonoid P₃] [Module S P₃]
    (f : M₁ →ₛₗ[σ] P₁) (g : M₂ →ₛₗ[σ] P₂) (h : M₃ →ₛₗ[σ] P₃) (x : M₁ ⊗[R] M₂ ⊗[R] M₃) :
    TensorProduct.assoc S P₁ P₂ P₃ (map (map f g) h x) =
      map f (map g h) (TensorProduct.assoc R M₁ M₂ M₃ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y z =>
    induction y using TensorProduct.inductionOn with
    | tmul x y => simp
    | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, hx, hx']

/-- The left unitor commutes with the tensor product of a semilinear map `g : R → S` and a
semilinear map `f`, up to the scalar `g 1`. -/
theorem lid_map (g : R →ₛₗ[σ] S) (f : M →ₛₗ[σ] P) (x : R ⊗[R] M) :
    TensorProduct.lid S P (map g f x) = g 1 • f (TensorProduct.lid R M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    have hr : g r = σ r * g 1 := by rw [← smul_eq_mul, ← map_smulₛₗ, smul_eq_mul, mul_one]
    rw [map_tmul, lid_tmul, lid_tmul, map_smulₛₗ, hr, mul_comm, mul_smul]
  | add x x' hx hx' => simp only [map_add, smul_add, hx, hx']

/-- Evaluating `rTensorHomToHomRTensor x` at `m` is tensoring the evaluation at `m` with `Q`. -/
theorem rTensorHomToHomRTensor_apply_eq_rTensor (x : (M →ₛₗ[σ] P) ⊗[S] Q) (m : M) :
    rTensorHomToHomRTensor σ M P Q x m = (LinearMap.id.flip m).rTensor Q x := by
  induction x using TensorProduct.inductionOn with
  | tmul f q => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- If `F : Hom(M, P) → Hom(M', P')` commutes with evaluation, `F f m' = g (f m)`, then
evaluating `(F ⊗ 1) x` at `m'` is `(g ⊗ 1)` of the value of `x` at `m`. -/
theorem rTensorHomToHomRTensor_rTensor_apply {F : (M →ₛₗ[σ] P) →ₗ[S] M' →ₛₗ[σ'] P'}
    {g : P →ₗ[S] P'} {m : M} {m' : M'} (h : ∀ f, F f m' = g (f m))
    (x : (M →ₛₗ[σ] P) ⊗[S] Q) :
    rTensorHomToHomRTensor σ' M' P' Q (F.rTensor Q x) m' =
      g.rTensor Q (rTensorHomToHomRTensor σ M P Q x m) := by
  induction x using TensorProduct.inductionOn with
  | tmul f q => simp [h]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Evaluating `(1 ⊗ g) x` at `m` is `(1 ⊗ g)` of the value of `x` at `m`. -/
@[simp]
theorem rTensorHomToHomRTensor_lTensor_apply {Q' : Type*} [AddCommMonoid Q'] [Module S Q']
    (x : (M →ₛₗ[σ] P) ⊗[S] Q) (g : Q →ₗ[S] Q') (m : M) :
    rTensorHomToHomRTensor σ M P Q' (g.lTensor _ x) m =
      g.lTensor P (rTensorHomToHomRTensor σ M P Q x m) := by
  simp only [rTensorHomToHomRTensor_apply_eq_rTensor, LinearMap.lTensor_rTensor_comm]

/-- Exchanging the tensor factors turns the canonical map `Hom(M, P) ⊗ Q → Hom(M, P ⊗ Q)` into
`Q ⊗ Hom(M, P) → Hom(M, Q ⊗ P)`. -/
theorem lTensorHomToHomLTensor_comm_apply (z : (M →ₛₗ[σ] P) ⊗[S] Q) (m : M) :
    lTensorHomToHomLTensor σ M Q P (TensorProduct.comm S _ Q z) m =
      TensorProduct.comm S P Q (rTensorHomToHomRTensor σ M P Q z m) := by
  induction z using TensorProduct.inductionOn with
  | tmul f q => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

section Evaluation

variable {R M P Q : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P]
  [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Evaluation `Hom(M, P) ⊗ M → P`, tensored with `Q`, sends `x ⊗ m`, for `x : Hom(M, P) ⊗ Q`, to
the value of `x` at `m`. -/
@[simp]
theorem rTensor_lift_id_rTensor_mk_flip (x : (M →ₗ[R] P) ⊗[R] Q) (m : M) :
    (lift LinearMap.id).rTensor Q (((mk R (M →ₗ[R] P) M).flip m).rTensor Q x) =
      rTensorHomToHomRTensor (.id R) M P Q x m := by
  have h : lift LinearMap.id ∘ₗ (mk R (M →ₗ[R] P) M).flip m = LinearMap.id.flip m := by
    ext; simp
  rw [← LinearMap.rTensor_comp_apply, h, rTensorHomToHomRTensor_apply_eq_rTensor]

/-- Evaluation `Hom(M, P) ⊗ M → P`, tensored with `Q`, sends `f ⊗ y`, for `y : M ⊗ Q`, to
`(f ⊗ 1) y`. -/
@[simp]
theorem rTensor_lift_id_rTensor_mk (y : M ⊗[R] Q) (f : M →ₗ[R] P) :
    (lift LinearMap.id).rTensor Q ((mk R (M →ₗ[R] P) M f).rTensor Q y) = f.rTensor Q y := by
  have h : lift LinearMap.id ∘ₗ mk R (M →ₗ[R] P) M f = f := by
    ext; simp
  rw [← LinearMap.rTensor_comp_apply, h]

end Evaluation

/-- **Coefficients of an eigenvector of `Φ ⊗ Ψ`.** Let `e` be a basis of `N`. If `(Φ ⊗ Ψ) ^ n`
multiplies `∑ i, x i ⊗ e i` by `d`, and `Ψ ^ n` multiplies each `e i` that occurs in the sum by
`β i`, then `β i • Φ ^ n (x i) = d • x i`. -/
theorem smul_iterate_apply_of_iterate_map_sum {R M N ι : Type*} [CommSemiring R] {σ : R →+* R}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {Φ : M →ₛₗ[σ] M}
    {Ψ : N →ₛₗ[σ] N} {e : Module.Basis ι R N} {x : ι →₀ M} {n : ℕ} {β : ι → R} {d : R}
    (he : ∀ i ∈ x.support, Ψ^[n] (e i) = β i • e i)
    (hx : (map Φ Ψ)^[n] (x.sum fun i m ↦ m ⊗ₜ e i) = d • x.sum fun i m ↦ m ⊗ₜ e i)
    (i : ι) : β i • Φ^[n] (x i) = d • x i := by
  classical
  by_cases hi : i ∈ x.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hi, iterate_map_zero, smul_zero, smul_zero]
  -- Compare the coefficients of `e i`.
  have h := congrArg (LinearMap.tensorComponent (M := M) (e.coord i)) hx
  simp only [Finsupp.sum, TauCeti.iterate_map_sum, iterate_map_tmul, map_sum, map_smul,
    LinearMap.tensorComponent_tmul] at h
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hij ↦ by simp [he j hj, hij],
    Finset.sum_eq_single_of_mem i hi fun j _ hij ↦ by simp [hij]] at h
  simpa [he i hi] using h

section BaseChange

variable {A B Ω Ω' M N : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid Ω] [Module A Ω] [AddCommMonoid Ω'] [Module B Ω']
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]

/-- Evaluation at `1 ⊗ m` commutes with base change of Hom-valued one-forms via
`LinearMap.tensorProduct`. -/
theorem rTensorHomToHomRTensor_rTensor_tensorProduct_one_tmul (φ : B ⊗[A] Ω →ₗ[B] Ω') (b : B)
    (t : (M →ₗ[A] N) ⊗[A] Ω) (m : M) :
    rTensorHomToHomRTensor (.id B) (B ⊗[A] M) (B ⊗[A] N) Ω'
        ((LinearMap.tensorProduct A B M N).rTensor Ω'
          (φ.lTensor _ (AlgebraTensorModule.distribBaseChange A B (M →ₗ[A] N) Ω (b ⊗ₜ t))))
        (1 ⊗ₜ m) =
      φ.lTensor _ (AlgebraTensorModule.distribBaseChange A B N Ω
        (b ⊗ₜ rTensorHomToHomRTensor (.id A) M N Ω t m)) := by
  rw [rTensorHomToHomRTensor_apply_eq_rTensor, ← LinearMap.rTensor_comp_apply]
  have hcomp :
      (LinearMap.id (R := B) (M := B ⊗[A] M →ₗ[B] B ⊗[A] N)).flip (1 ⊗ₜ[A] m) ∘ₗ
        LinearMap.tensorProduct A B M N =
      ((LinearMap.id (R := A) (M := M →ₗ[A] N)).flip m).baseChange B := by
    ext f
    simp
  rw [hcomp, rTensor_baseChange_lTensor_distribBaseChange, rTensorHomToHomRTensor_apply_eq_rTensor]

end BaseChange

section MapOfCompatibleSMul

variable {R O P Q : Type*} [CommSemiring R] [CommSemiring O]
  [AddCommMonoid P] [Module R P] [Module O P] [AddCommMonoid Q] [Module R Q] [Module O Q]
  [LinearMap.CompatibleSMul P Q R O]

/-- The projections `A ⊗[R] P → A ⊗[O] P` are natural in the `O`-module `P`. The actions of `R` and
`O` only have to be compatible, as for a tower `R → O → A` with `IsScalarTower R O P` and
`IsScalarTower R O Q`; `O` need not be an `R`-algebra. -/
theorem mapOfCompatibleSMul_comp_baseChange_restrictScalars (A : Type*) [CommSemiring A]
    [Algebra R A] [Algebra O A] [CompatibleSMul O R A P] [CompatibleSMul O R A Q] (f : P →ₗ[O] Q) :
    mapOfCompatibleSMul O R A A Q ∘ₗ (f.restrictScalars R).baseChange A =
      f.baseChange A ∘ₗ mapOfCompatibleSMul O R A A P := by
  ext
  simp

end MapOfCompatibleSMul

end TensorProduct

namespace TensorProduct.AlgebraTensorModule

section RTensor

variable {R S M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- An `S`-linear map on the left factor of a tensor product over `R` commutes with an `R`-linear
map on the right factor, as `S`-linear maps. -/
theorem rTensor_comp_lTensor_comm [Semiring S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    [Module S N] [IsScalarTower R S N] {P Q : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (f : M →ₗ[S] N) (g : P →ₗ[R] Q) :
    rTensor R Q f ∘ₗ lTensor S M g = lTensor S N g ∘ₗ rTensor R P f :=
  AlgebraTensorModule.ext fun _ _ ↦ by simp

/-- If `g ∘ₗ f = s • id`, then the same holds after tensoring on the right with an
`R`-module `P`. -/
theorem rTensor_comp_rTensor_eq_smul_id [CommSemiring S] [Algebra R S] [Module S M]
    [IsScalarTower R S M] [Module S N] [IsScalarTower R S N] (P : Type*) [AddCommMonoid P]
    [Module R P]
    {f : M →ₗ[S] N} {g : N →ₗ[S] M} {s : S} (h : g ∘ₗ f = s • LinearMap.id) :
    rTensor R P g ∘ₗ rTensor R P f = s • LinearMap.id := by
  refine AlgebraTensorModule.ext fun x y ↦ ?_
  simpa [smul_tmul'] using congrArg (· ⊗ₜ[R] y) (LinearMap.congr_fun h x)

end RTensor

end TensorProduct.AlgebraTensorModule
