/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Twisted
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic

/-!
# The box tensor product of a type `AA` bimodule with a type `D` structure

Gluing a bordered three-manifold `Y₁` with two boundary components, parametrized by `Z₁` and `Z₂`,
to a bordered three-manifold `Y₂` with boundary `-Z₂` gives a bordered three-manifold with boundary
`Z₁`. Its type `A` module is the box tensor product `M ⊠ N` of the type `AA` bimodule `M` of `Y₁`
with the type `D` structure `N` of `Y₂` over the algebra `A` of `Z₂`. A type `AA` bimodule is an
ungraded `A∞` bimodule `_B M_A` (`TauCeti.UngradedAInfinityBimodule`), here with a left action of an
algebra `B` which is the opposite of the algebra of `Z₁`, and `M ⊠ N` is an `A∞` module over `B`
with operations

`m_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (m_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`,

where `δ^k : N → A^{⊗ k} ⊗ N` is the `k`-fold iterate of the structure map of `N`. In a basis of
generators `X` of `N` with coefficient matrix `δ`, the elements of `M ⊠ N` are the row vectors
`φ : X → M`, and `δ^k x` is the sum over the paths `x = x₀ → ⋯ → x_k` of
`δ x₀ x₁ ⊗ ⋯ ⊗ δ xₖ₋₁ xₖ ⊗ xₖ`. So the operations of `M ⊠ N` are those of the matrix bimodule of
`M` (`TauCeti.UngradedAInfinityBimodule.matrix`) twisted on the right by the Maurer–Cartan element
`δ` of the matrix algebra (`TauCeti.TypeDStructure.typeAABoxAct`), and they form an `A∞` module over
`B` by `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`. As a module over the algebra
`Bᵐᵒᵖ` of `Z₁`, acting on the right as for every type `A` module, this is
`TauCeti.TypeDStructure.typeAABoxModule`.

The sums over `k` are infinite in general, and the box tensor product needs a boundedness
hypothesis. Either of the two hypotheses of the box tensor product of a type `A` module with a
type `D` structure (`TauCeti.TypeDStructure.typeABoxDifferential`) suffices:

* the bimodule is bounded on the right: for each number `i` of left inputs, its operations
  `m_{i,1,k}` vanish for all large `k`;
* the type `D` structure is bounded (`TauCeti.TypeDStructure.IsBounded`): its iterates `δ^k`
  vanish for all large `k`.

With no left inputs, `m₁` of `M ⊠ N` is the box tensor differential of the underlying right module
of `M` with `N` (`TauCeti.TypeDStructure.typeAABoxAct_zero`): forgetting the left action of `M ⊠ N`
is forming the box tensor product of `M` with its left action forgotten.

This file treats the box tensor product on all row vectors `X → M`. The restriction to the
submodule `M ⊗_I N` over the idempotents (`TauCeti.TypeDStructure.typeABoxTensor` for type `A`
modules) is not treated here.

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxAct`: the operations of `M ⊠ N`, with left inputs in `B`.
* `TauCeti.TypeDStructure.typeAABoxModule`: `M ⊠ N` as an `A∞` right module over `Bᵐᵒᵖ`, when the
  bimodule or the type `D` structure is bounded.

## Main results

* `TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum`,
  `TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeAABoxAct_apply_eq_sum_of_iteratedCoeff_eq_zero`: the operations of
  `M ⊠ N` as finite sums over paths of generators, in general and under each boundedness
  hypothesis.
* `TauCeti.TypeDStructure.bimoduleMatrixAct_eq_zero_of_iteratedCoeff_eq_zero` and
  `TauCeti.TypeDStructure.IsBounded.exists_bimoduleMatrixAct_eq_zero`: the operations of a matrix
  bimodule vanish along `δ` in the arities where `δⁿ` vanishes, so from some arity on for a bounded
  type `D` structure.
* `TauCeti.TypeDStructure.typeAABoxModule_act`: the operations of the module over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxAct_zero` and `TauCeti.TypeDStructure.typeAABoxModule_act_zero`:
  the operation `m₁` of `M ⊠ N` is the box tensor differential of the underlying right module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, and their boundedness hypotheses).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {X : Type*} [Fintype X] [DecidableEq X]

/-- The operations of the **box tensor product** `M ⊠ N` of a type `AA` bimodule `M` with a type
`D` structure `N`, on all row vectors `φ : X → M`:
`m_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (m_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))`. They are the operations
of the matrix bimodule of `M` twisted on the right by the coefficient matrix of `N`. The sums are
finite when `M` or `N` is bounded; otherwise this is `0` by the convention of
`TauCeti.UngradedAInfinityBimodule.twistedLeftAct`. -/
noncomputable def typeAABoxAct (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (i : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X → M) :=
  (Mm.matrix X).twistedLeftAct N.coeff i

theorem typeAABoxAct_def (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (i : ℕ) : N.typeAABoxAct Mm i = (Mm.matrix X).twistedLeftAct N.coeff i :=
  (rfl)

/-- **The operations of `M ⊠ N` as sums over paths.** When the operations
`m_{i,1,n}(b, ·, δ, …, δ)` of the matrix bimodule vanish for `n ≥ K`, the `z`-component of
`m_{i+1}(b, φ)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`m_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxAct_apply_eq_sum (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _
    (by simpa only [UngradedAInfinityBimodule.matrix_act] using hK)]
  simp only [Finset.sum_apply, UngradedAInfinityBimodule.matrix_act,
    UngradedAInfinityBimodule.matrixAct_apply]

/-- **The operations of `M ⊠ N` for a bimodule bounded on the right, as sums over paths.** If the
operations `m_{i,1,n}` of `M` vanish for `n ≥ K`, the `z`-component of `m_{i+1}(b, φ)` is the
sum, over the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of
`m_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxAct_apply_eq_sum_of_act_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ} (hK : ∀ n, K ≤ n → Mm.act i n = 0)
    (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxAct_apply_eq_sum Mm (fun n hn b' => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), zero_apply, zero_apply]) b φ z

/-- If the iterate `δⁿ` of `N` vanishes, so does the operation `m_{i,1,n}(b, ·, ·)` of the matrix
bimodule on every tuple of copies of the coefficient matrix of `N` and of its derivative. -/
theorem bimoduleMatrixAct_eq_zero_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i n : ℕ} (hn : ∀ x z, N.iteratedCoeff n x z = 0)
    (b : Fin i → B) {F : Fin n → Matrix X X A} (hF : ∀ l, F l = N.coeff ∨ F l = N.coeff.map dA) :
    Mm.matrixAct X i n b F = 0 := by
  rw [Mm.matrixAct_apply_eq, N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ hn hF]

/-- **The operations of `M ⊠ N` for a bounded type `D` structure, as sums over paths.** If the
iterates `δⁿ` of `N` vanish for `n ≥ K`, as they do from some `K` on when `N` is bounded
(`TauCeti.TypeDStructure.isBounded_iff`), the `z`-component of `m_{i+1}(b, φ)` is the sum, over
the paths `x₀ → ⋯ → xₙ = z` of length `n < K`, of `m_{i,1,n}(b, φ x₀, δ x₀ x₁, …, δ xₙ₋₁ xₙ)`. -/
theorem typeAABoxAct_apply_eq_sum_of_iteratedCoeff_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M) {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ x z, N.iteratedCoeff n x z = 0) (b : Fin i → B) (φ : X → M) (z : X) :
    N.typeAABoxAct Mm i b φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then
        Mm.act i n b (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  N.typeAABoxAct_apply_eq_sum Mm (fun n hn b' =>
    N.bimoduleMatrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) b' fun _ => Or.inl rfl) b φ z

/-- **The operations of a bounded type `D` structure vanish along `δ` from some arity on.** If `N`
is bounded, there is a `K` such that `m_{i,1,n}(b, ·, δ, …, δ)` of the matrix bimodule of every
`A∞` bimodule vanishes for `n ≥ K`. -/
theorem IsBounded.exists_bimoduleMatrixAct_eq_zero {N : TypeDStructure dA ι X}
    (hN : N.IsBounded) :
    ∃ K, ∀ {B M : Type*} [Ring B] [Algebra R B] [AddCommGroup M] [Module R M] {dB : B →ₗ[R] B}
      (Mm : UngradedAInfinityBimodule dB dA M) (i n : ℕ), K ≤ n → ∀ b : Fin i → B,
        (Mm.matrixAct X i n b fun _ => N.coeff) = 0 :=
  hN.exists_ungradedMatrixAct_eq_zero.imp fun _ hK _ _ _ _ _ _ _ Mm _ _ hn b => by
    rw [Mm.matrixAct_apply_eq, hK _ hn]

/-- Under either boundedness hypothesis, the operations of the matrix bimodule vanish for all large
numbers of right inputs, on the tuples of copies of the coefficient matrix of `N` and of its
derivative. -/
private theorem exists_matrixAct_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (F : Fin n → Matrix X X A),
      (∀ l, F l ∈ ({N.coeff, N.coeff.map dA} : Set (Matrix X X A))) →
        (Mm.matrix X).act i n b F = 0 := by
  rcases h with hN | hM
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun n hn b F hF => by
      rw [UngradedAInfinityBimodule.matrix_act]
      exact N.bimoduleMatrixAct_eq_zero_of_iteratedCoeff_eq_zero Mm (hK n hn) b hF⟩
  · obtain ⟨K, hK⟩ := hM i
    exact ⟨K, fun n hn b F _ => by
      rw [UngradedAInfinityBimodule.matrix_act, Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn),
        zero_apply, zero_apply]⟩

/-- **The box tensor product of a type `AA` bimodule with a type `D` structure.** Let `M` be a
type `AA` bimodule `_B M_A` and `N` a type `D` structure over `A`, and suppose that `N` is bounded
or that, for each number of left inputs, the operations of `M` vanish from some number of right
inputs on. Then the operations `TauCeti.TypeDStructure.typeAABoxAct` make the row vectors `X → M`
an `A∞` right module over `Bᵐᵒᵖ`, with `m_{n+1}(φ, c₁, …, cₙ) = m_{n+1}(unop cₙ, …, unop c₁, φ)`.
This is the box tensor product of a type `AA` bimodule with a type `D` structure of
Lipshitz–Ozsváth–Thurston, with `B` the opposite of the algebra over which the result is a type
`A` module. -/
noncomputable def typeAABoxModule (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (X → M) :=
  (Mm.matrix X).twistedLeftModule N.coeff N.map_coeff_add_coeff_mul_coeff (Or.inl rfl)
    (Or.inr rfl) (N.exists_matrixAct_eq_zero Mm h)

/-- The operation `m_{n+1}(·, c₁, …, cₙ)` of `M ⊠ N` over `Bᵐᵒᵖ` is the operation
`m_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem typeAABoxModule_act (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (N.typeAABoxModule Mm h).act n c = N.typeAABoxAct Mm n fun l => unop (c (Fin.rev l)) := by
  rw [typeAABoxAct_def]
  exact (Mm.matrix X).twistedLeftModule_act _ _ _ _ n c

/-- **Forgetting the left action.** The operation `m₁` of `M ⊠ N`, with no left input, is the box
tensor differential of the underlying right module of `M` with `N`. No boundedness is needed: the
two sides are the same sum, finite or not. -/
@[simp]
theorem typeAABoxAct_zero (N : TypeDStructure dA ι X) (Mm : UngradedAInfinityBimodule dB dA M)
    (b : Fin 0 → B) : N.typeAABoxAct Mm 0 b = N.typeABoxDifferential Mm.toRightModule := by
  set e := MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 => B)
    ((X → M) →ₗ[R] X → M)
  have h (n : ℕ) : ungradedBimoduleLeftFamily (Mm.matrix X).act n (fun _ => N.coeff) 0 =
      e ((Mm.toRightModule.matrix X).act n fun _ => N.coeff) :=
    MultilinearMap.ext fun b' => by
      simp only [e, ungradedBimoduleLeftFamily_apply, UngradedAInfinityBimodule.matrix_act,
        UngradedAInfinityBimodule.matrixAct_zero_left, UngradedAInfinityRightModule.matrix_act,
        MultilinearMap.constLinearEquivOfIsEmpty_apply, MultilinearMap.constOfIsEmpty_apply,
        Function.const_apply]
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_def, finsum_congr h,
    ← AddEquivClass.map_finsum e, typeABoxDifferential_def,
    UngradedAInfinityRightModule.twistedDifferential_def]
  simp only [e, MultilinearMap.constLinearEquivOfIsEmpty_apply,
    MultilinearMap.constOfIsEmpty_apply, Function.const_apply]

/-- The operation `m₁` of `M ⊠ N` over `Bᵐᵒᵖ` is the box tensor differential of the underlying
right module of `M` with `N`. -/
theorem typeAABoxModule_act_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (c : Fin 0 → Bᵐᵒᵖ) :
    (N.typeAABoxModule Mm h).act 0 c = N.typeABoxDifferential Mm.toRightModule := by
  rw [typeAABoxModule_act, typeAABoxAct_zero]

end TypeDStructure

end TauCeti
