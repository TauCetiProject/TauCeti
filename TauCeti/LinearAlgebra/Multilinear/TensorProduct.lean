/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Multilinear maps of tensor product arguments

For multilinear maps `μ : Aⁿ → P` and `ν : Bⁿ → Q`, there is a unique multilinear map
`(A ⊗ B)ⁿ → P ⊗ Q` sending `(a₁ ⊗ b₁, …, aₙ ⊗ bₙ)` to `μ (a₁, …, aₙ) ⊗ ν (b₁, …, bₙ)`
(`MultilinearMap.tensorMap`, `MultilinearMap.tensorMap_apply_tmul`). It is constructed by
induction on `n`, separating the first argument with `MultilinearMap.curryLeft`: a linear map out
of `A ⊗ B` is determined by a bilinear map on `A × B`. The construction is bilinear in `μ` and
`ν` (`MultilinearMap.tensorMapₗ`).

Uniqueness is the statement that a multilinear map whose arguments lie in `A ⊗ B` is determined
by its values when every argument is a pure tensor (`MultilinearMap.ext_tmul`), since the pure
tensors span `A ⊗ B`. This reduces identities between multilinear expressions in tensor product
arguments to the case of pure tensors, also after applying linear maps to the values, for instance
reading off a single entry of a matrix-valued map (`MultilinearMap.map_apply_eq_map_apply_of_tmul`).

## Main definitions

* `MultilinearMap.tensorMapₗ`: the bilinear map `(μ, ν) ↦ ((aᵢ ⊗ bᵢ)ᵢ ↦ μ a ⊗ ν b)`.
* `MultilinearMap.tensorMap`: its value at `μ` and `ν`.
* `MultilinearMap.lTensorMul`: the extension `B ⊗ −` of a multilinear map with values in linear
  maps.

## Main results

* `MultilinearMap.tensorMap_apply_tmul`: the value of `tensorMap μ ν` on pure tensors.
* `MultilinearMap.lTensorMul_tmul_tmul`: the value of `F.lTensorMul B` on pure tensors.
* `MultilinearMap.tensorMap_apply_eq_zero`: `tensorMap μ ν` vanishes when one of its arguments is
  a pure tensor `u ⊗ v` such that `μ` vanishes whenever the same argument is `u`.
* `MultilinearMap.ext_tmul`: multilinear maps of tensor product arguments agreeing on pure tensors
  are equal.
* `MultilinearMap.map_apply_eq_map_apply_of_tmul`: `φ ∘ f` and `ψ ∘ g` agree everywhere once they
  agree on pure tensors.

**Extending the scalars of the arguments along an algebra.** For an `R`-algebra `B`, a
multilinear map `F` of `n` arguments in `A` with values in linear maps `M → N` extends to the
multilinear map of `n` arguments in `A ⊗ B` with values in linear maps `B ⊗ M → B ⊗ N` sending
`(a₁ ⊗ b₁, …, aₙ ⊗ bₙ)` to `b₀ ⊗ m ↦ b₀ b₁ ⋯ bₙ ⊗ F (a₁, …, aₙ) m`
(`MultilinearMap.lTensorMul`, `MultilinearMap.lTensorMul_tmul_tmul`). Its values are `B`-linear for
left multiplication on the factor `B` (`MultilinearMap.lTensorMul_apply_smul`). Applied to the
operations of an `A∞` module over `A` it gives the operations of `B ⊗ M` over `A ⊗ B`
(`TauCeti.UngradedAInfinityRightModule.lTensor`), and applied to the components of morphisms and
homotopies those of `B ⊗ −` on morphisms and homotopies.
-/

public section

open scoped TensorProduct

namespace MultilinearMap

section TensorMap

variable {R A B P Q : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- The bilinear map sending multilinear maps `μ : Aⁿ → P` and `ν : Bⁿ → Q` to the multilinear map
`(A ⊗ B)ⁿ → P ⊗ Q` with `(a₁ ⊗ b₁, …, aₙ ⊗ bₙ) ↦ μ a ⊗ ν b`
(`MultilinearMap.tensorMap_apply_tmul`). For `n + 1` arguments it separates the first one, on
which it is the linear map out of `A ⊗ B` of the bilinear map
`(a, b) ↦ tensorMapₗ n (μ.curryLeft a) (ν.curryLeft b)`: it curries `μ` and `ν`
(`multilinearCurryLeftEquiv`), takes the tensor product of the curried maps
(`TensorProduct.mapBilinear`), composes with `TensorProduct.lift (tensorMapₗ n)` and uncurries,
each step being linear. -/
noncomputable def tensorMapₗ : (n : ℕ) →
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) P →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n => B) Q →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] B) (P ⊗[R] Q)
  | 0 => LinearMap.mk₂ R (fun μ ν => constOfIsEmpty (RingHom.id R) _ (μ 0 ⊗ₜ ν 0))
      (fun _ _ _ => by ext; simp [TensorProduct.add_tmul])
      (fun _ _ _ => by ext; simp [TensorProduct.smul_tmul'])
      (fun _ _ _ => by ext; simp [TensorProduct.tmul_add])
      (fun _ _ _ => by ext; simp [TensorProduct.tmul_smul])
  | n + 1 => ((TensorProduct.mapBilinear (RingHom.id R) A B _ _).compr₂
      ((multilinearCurryLeftEquiv (RingHom.id R) (fun _ => A ⊗[R] B) (P ⊗[R] Q)).symm.toLinearMap ∘ₗ
        LinearMap.llcomp R (A ⊗[R] B) _ _ (TensorProduct.lift (tensorMapₗ n)))).compl₁₂
      (multilinearCurryLeftEquiv (RingHom.id R) (fun _ => A) P).toLinearMap
      (multilinearCurryLeftEquiv (RingHom.id R) (fun _ => B) Q).toLinearMap

/-- The multilinear map `(A ⊗ B)ⁿ → P ⊗ Q` of multilinear maps `μ : Aⁿ → P` and `ν : Bⁿ → Q`,
sending `(a₁ ⊗ b₁, …, aₙ ⊗ bₙ)` to `μ a ⊗ ν b` (`MultilinearMap.tensorMap_apply_tmul`); it is the
only such multilinear map (`MultilinearMap.ext_tmul`). -/
noncomputable def tensorMap {n : ℕ} (μ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) P)
    (ν : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) Q) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] B) (P ⊗[R] Q) :=
  tensorMapₗ n μ ν

theorem tensorMap_def {n : ℕ} (μ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) P)
    (ν : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) Q) :
    tensorMap μ ν = tensorMapₗ n μ ν :=
  (rfl)

/-- **The tensor map on pure tensors**: `tensorMap μ ν (a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = μ a ⊗ ν b`. -/
@[simp]
theorem tensorMap_apply_tmul {n : ℕ} (μ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) P)
    (ν : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) Q) (a : Fin n → A) (b : Fin n → B) :
    tensorMap μ ν (fun i => a i ⊗ₜ[R] b i) = μ a ⊗ₜ[R] ν b := by
  induction n with
  | zero =>
    rw [tensorMap_def, tensorMapₗ, LinearMap.mk₂_apply, constOfIsEmpty_apply,
      Function.const_apply, Subsingleton.elim a 0, Subsingleton.elim b 0]
  | succ n ih =>
    rw [tensorMap_def, tensorMapₗ]
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, multilinearCurryLeftEquiv_symm_apply, LinearMap.llcomp_apply,
      TensorProduct.mapBilinear_apply, LinearMap.uncurryLeft_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, multilinearCurryLeftEquiv_apply]
    rw [← tensorMap_def]
    -- The tail of a tuple of pure tensors is the tuple of pure tensors of the tails.
    rw [show Fin.tail (fun i => a i ⊗ₜ[R] b i) = fun i => Fin.tail a i ⊗ₜ[R] Fin.tail b i from rfl,
      ih, curryLeft_apply, curryLeft_apply, Fin.cons_self_tail, Fin.cons_self_tail]

/-- The tensor map vanishes when its first input does. -/
@[simp]
theorem tensorMap_zero_left {n : ℕ} (ν : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) Q) :
    tensorMap (0 : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) P) ν = 0 := by
  rw [tensorMap_def, LinearMap.map_zero₂]

/-- **The tensor map vanishes along a factor on which `μ` vanishes.** If `μ` vanishes whenever
its argument `i` is `u`, then `tensorMap μ ν` vanishes whenever its argument `i` is a pure tensor
`u ⊗ v`, whatever its other arguments. -/
theorem tensorMap_apply_eq_zero {n : ℕ}
    {μ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) P}
    (ν : MultilinearMap (RingHom.id R) (fun _ : Fin n => B) Q) {i : Fin n} {u : A}
    (hμ : ∀ a : Fin n → A, a i = u → μ a = 0) {v : B} {x : Fin n → A ⊗[R] B}
    (hx : x i = u ⊗ₜ[R] v) : tensorMap μ ν x = 0 := by
  classical
  let s : Fin n → Set (A ⊗[R] B) := fun j =>
    if j = i then {u ⊗ₜ[R] v} else {t | ∃ a b, a ⊗ₜ[R] b = t}
  have hm := map_mem_span_image_pi (tensorMap μ ν) s (m := x) fun j => by
    by_cases hj : j = i
    · subst hj
      exact Submodule.subset_span (by simp [s, hx])
    · simp only [s, hj, ite_false, TensorProduct.span_tmul_eq_top, Submodule.mem_top]
  have hzero : tensorMap μ ν '' Set.univ.pi s ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    have hpure : ∀ j, ∃ a b, y j = a ⊗ₜ[R] b ∧ (j = i → a = u) := fun j => by
      by_cases hj : j = i
      · subst hj
        have : y j = u ⊗ₜ[R] v := by simpa [s] using hy j (Set.mem_univ j)
        exact ⟨u, v, this, fun _ => rfl⟩
      · obtain ⟨a, b, hab⟩ : ∃ a b, a ⊗ₜ[R] b = y j := by
          simpa [s, hj] using hy j (Set.mem_univ j)
        exact ⟨a, b, hab.symm, fun h => (hj h).elim⟩
    choose a b hab hai using hpure
    obtain rfl : y = fun j => a j ⊗ₜ[R] b j := funext fun j => hab j
    rw [tensorMap_apply_tmul, hμ a (hai i rfl), TensorProduct.zero_tmul, Set.mem_singleton_iff]
  have := Submodule.span_mono hzero hm
  rwa [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this

end TensorMap

section Ext

variable {R A B N ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] [AddCommMonoid N] [Module R N] [Finite ι]

/-- **Multilinear maps of tensor product arguments are determined by their values on pure
tensors**, since the pure tensors span `A ⊗ B`: the values of the pair `(f, g)` on pure tensors
lie in the diagonal of `N × N`, hence so do all its values. -/
theorem ext_tmul {f g : MultilinearMap (RingHom.id R) (fun _ : ι => A ⊗[R] B) N}
    (h : ∀ (a : ι → A) (b : ι → B), f (fun i => a i ⊗ₜ[R] b i) = g (fun i => a i ⊗ₜ[R] b i)) :
    f = g := by
  ext m
  have hm := map_mem_span_image_pi (f.prod g) (fun _ => {t | ∃ a b, a ⊗ₜ[R] b = t})
    (m := m) fun i => by rw [TensorProduct.span_tmul_eq_top]; trivial
  have hdiag : f.prod g '' Set.univ.pi (fun _ => {t : A ⊗[R] B | ∃ a b, a ⊗ₜ[R] b = t}) ⊆
      LinearMap.eqLocus (LinearMap.fst R N N) (LinearMap.snd R N N) := by
    rintro _ ⟨m', hm', rfl⟩
    choose a b hab using fun i => hm' i (Set.mem_univ i)
    obtain rfl : m' = fun i => a i ⊗ₜ[R] b i := funext fun i => (hab i).symm
    exact h a b
  exact Submodule.span_le.2 hdiag hm

/-- Multilinear maps `f` and `g` of tensor product arguments, followed by linear maps `φ` and `ψ`
into a common module, agree everywhere once they agree on pure tensors: `φ (f m) = ψ (g m)`. -/
theorem map_apply_eq_map_apply_of_tmul {N' P : Type*} [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P] [Module R P] {f : MultilinearMap (RingHom.id R) (fun _ : ι => A ⊗[R] B) N}
    {g : MultilinearMap (RingHom.id R) (fun _ : ι => A ⊗[R] B) N'} (φ : N →ₗ[R] P)
    (ψ : N' →ₗ[R] P)
    (h : ∀ (a : ι → A) (b : ι → B),
      φ (f fun i => a i ⊗ₜ[R] b i) = ψ (g fun i => a i ⊗ₜ[R] b i))
    (m : ι → A ⊗[R] B) : φ (f m) = ψ (g m) := by
  have hfg : φ.compMultilinearMap f = ψ.compMultilinearMap g :=
    ext_tmul fun a b => by simp only [LinearMap.compMultilinearMap_apply, h]
  simpa only [LinearMap.compMultilinearMap_apply] using DFunLike.congr_fun hfg m

end Ext

section LTensorMul

variable {R A B M N : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Semiring B]
  [Algebra R B] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The evaluation `φ ⊗ b ↦ (b₀ ⊗ m ↦ b₀ b ⊗ φ m)`. -/
private noncomputable def lTensorMulEval :
    (M →ₗ[R] N) ⊗[R] B →ₗ[R] (B ⊗[R] M →ₗ[R] B ⊗[R] N) :=
  TensorProduct.lift
    ((TensorProduct.mapBilinear (RingHom.id R) B M B N).flip.compl₂ (LinearMap.mul R B).flip)

private theorem lTensorMulEval_tmul_tmul (φ : M →ₗ[R] N) (b b₀ : B) (m : M) :
    lTensorMulEval (φ ⊗ₜ[R] b) (b₀ ⊗ₜ[R] m) = (b₀ * b) ⊗ₜ[R] φ m := by
  simp [lTensorMulEval]

/-- The evaluation map is `B`-linear for left multiplication on the factor `B`. -/
private theorem lTensorMulEval_smul (z : (M →ₗ[R] N) ⊗[R] B) (b : B) (y : B ⊗[R] M) :
    lTensorMulEval z (b • y) = b • lTensorMulEval z y := by
  induction z using TensorProduct.inductionOn with
  | tmul φ c =>
    induction y using TensorProduct.inductionOn with
    | tmul b₀ m => simp [TensorProduct.smul_tmul', lTensorMulEval_tmul_tmul, mul_assoc]
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', smul_add]

variable (B) in
/-- **Extension of a multilinear map along an algebra `B`.** For a multilinear map `F` of `n`
arguments in `A` with values in linear maps `M → N`, the multilinear map of `n` arguments in
`A ⊗ B` with values in linear maps `B ⊗ M → B ⊗ N` sending `(a₁ ⊗ b₁, …, aₙ ⊗ bₙ)` to
`b₀ ⊗ m ↦ b₀ b₁ ⋯ bₙ ⊗ F (a₁, …, aₙ) m` (`MultilinearMap.lTensorMul_tmul_tmul`). For `n = 0` it
is `b₀ ⊗ m ↦ b₀ ⊗ F () m`. -/
noncomputable def lTensorMul {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] B) (B ⊗[R] M →ₗ[R] B ⊗[R] N) :=
  lTensorMulEval.compMultilinearMap (F.tensorMap (MultilinearMap.mkPiAlgebraFin R n B))

/-- **`F.lTensorMul B` on pure tensors**: `(a₁ ⊗ b₁, …, aₙ ⊗ bₙ)` sends `b₀ ⊗ m` to
`b₀ b₁ ⋯ bₙ ⊗ F (a₁, …, aₙ) m`. -/
@[simp]
theorem lTensorMul_tmul_tmul {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)) (a : Fin n → A)
    (b : Fin n → B) (b₀ : B) (m : M) :
    F.lTensorMul B (fun i => a i ⊗ₜ[R] b i) (b₀ ⊗ₜ[R] m) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R] F a m := by
  simp [lTensorMul, lTensorMulEval_tmul_tmul, MultilinearMap.mkPiAlgebraFin_apply]

/-- **The values of `F.lTensorMul B` are `B`-linear** for left multiplication on the factor `B`. -/
theorem lTensorMul_apply_smul {n : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)) (x : Fin n → A ⊗[R] B)
    (b : B) (y : B ⊗[R] M) : F.lTensorMul B x (b • y) = b • F.lTensorMul B x y :=
  lTensorMulEval_smul _ b y

@[simp]
theorem lTensorMul_zero {n : ℕ} :
    (0 : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)).lTensorMul B = 0 := by
  rw [lTensorMul, tensorMap_zero_left, LinearMap.compMultilinearMap_zero]

@[simp]
theorem lTensorMul_add {n : ℕ}
    (F G : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)) :
    (F + G).lTensorMul B = F.lTensorMul B + G.lTensorMul B := by
  rw [lTensorMul, lTensorMul, lTensorMul, tensorMap_def, tensorMap_def, tensorMap_def,
    LinearMap.map_add₂, LinearMap.compMultilinearMap_add]

/-- **`F.lTensorMul B` vanishes along a factor on which `F` vanishes.** If `F` vanishes whenever
its argument `i` is `u`, then `F.lTensorMul B` vanishes whenever its argument `i` is a pure tensor
`u ⊗ v`. -/
theorem lTensorMul_apply_eq_zero {n : ℕ}
    {F : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)} {i : Fin n} {u : A}
    (hF : ∀ a : Fin n → A, a i = u → F a = 0) {v : B} {x : Fin n → A ⊗[R] B}
    (hx : x i = u ⊗ₜ[R] v) : F.lTensorMul B x = 0 := by
  rw [lTensorMul, LinearMap.compMultilinearMap_apply, tensorMap_apply_eq_zero _ hF hx]
  exact LinearMap.map_zero _

end LTensorMul

end MultilinearMap
