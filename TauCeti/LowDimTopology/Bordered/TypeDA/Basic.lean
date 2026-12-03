/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Submatrix
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.RingTheory.Idempotents.Corner.Peirce

/-!
# Type `DA` bimodules and associativity of the box tensor product

Bordered Heegaard Floer homology attaches to a three-manifold with two parametrized boundary
components a type `DA` bimodule, and gluing along one boundary component is a box tensor product.
This file sets up type `DA` bimodules over ungraded differential algebras
(`TauCeti.IsUngradedDGAlgebra`) over a ring of characteristic two, their box tensor products with
differential modules on one side and with type `D` structures on the other, the latter also over
the idempotents, and the associativity `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)` relating the two.

A type `DA` bimodule `P = ^B P_A`, of type `D` over `(B, dB)` on the left and of type `A` over
`(A, dA)` on the right, has operations `δ¹_{n+1} : P ⊗ A^{⊗ n} → B ⊗ P` for every `n ≥ 0`. As for
type `D` structures (`TauCeti.TypeDStructure`), we describe it in a basis of generators `y : Y`,
each lying in the summand of an idempotent `ιB (idem y)` of `B`:
`δ¹_{n+1}(y, a₁, …, aₙ) = ∑ y', δₙ(a) y y' ⊗ y'`, with coefficient matrices `δₙ(a₁, …, aₙ)`
multilinear in the inputs (`TauCeti.TypeDAStructure`). The structure relation of length `n` is

`∑_{i + j = n} δᵢ(a₁, …, aᵢ) * δⱼ(aᵢ₊₁, …, aₙ) + dB δₙ(a)`
`  + ∑_l δₙ(a₁, …, dA aₗ, …, aₙ) + ∑_l δₙ₋₁(a₁, …, aₗ aₗ₊₁, …, aₙ) = 0`,

the matrix form of `(μ₂ ⊗ 1) ∘ (1 ⊗ δ¹) ∘ δ¹ + (μ₁ ⊗ 1) ∘ δ¹ + δ¹ ∘ (1 ⊗ d) + δ¹ ∘ (1 ⊗ μ₂) = 0`,
with no signs over a ring of characteristic two. Only the idempotents of `B` are recorded in the
structure. The idempotents of `A` at the generators enter through the predicate
`TauCeti.TypeDAStructure.IsRightIdemCompatible`, for the box tensor product over the idempotents
below. That box tensor product does not need strict unitality
(`TauCeti.TypeDAStructure.IsStrictlyUnital`: the operations with an idempotent input are those of a
unit), which enters only with the morphisms it induces.

* **The type `A` module `M ⊠ P`.** For a differential right `B`-module `(M, dM)`, the row vectors
  `Y → M`, standing for `∑ y, ψ y ⊗ y`, form an `A∞` right module over `A`
  (`TauCeti.TypeDAStructure.boxModule`) with `m₁ ψ = dM ψ + ψ ⬝ δ₀` and
  `m_{n+1}(ψ, a) = ψ ⬝ δₙ(a)` for `n ≥ 1`, where `ψ ⬝ F = TauCeti.continuationMap R M F ψ`. Its
  `A∞` relations are the structure relations of `P`.
* **The type `D` structure `P ⊠ N`.** For a type `D` structure `N` over `A` with generators `X`,
  `P ⊠ N` is the type `D` structure over `B` on the generators `y ⊗ x`, written `(y, x)`, with
  `δ¹ (y ⊗ x) = ∑_k (δ¹_{k+1} ⊗ 1) (y ⊗ δᵏ x)` (`TauCeti.TypeDAStructure.boxTypeD`), where
  `δᵏ` is the iterate `TauCeti.TypeDStructure.iteratedCoeff`. The sum is finite when `N` is
  bounded or the operations of `P` vanish from some arity on.
* **Boundedness of `P ⊠ N`.** A finite set of generators does not make `P ⊠ N` bounded, so its
  boundedness is a separate statement. If the coefficients of `N` strictly increase a height `h`
  and those of `δ¹₁` of `P` strictly increase a height `g`, then the coefficients of `P ⊠ N`
  strictly increase the height `(c + 1) h(x) + g(y)` on its generators `(y, x)`, with `c` the
  largest value of `g` (`TauCeti.TypeDAStructure.lt_of_boxCoeff_ne_zero`), and `P ⊠ N` is bounded
  (`TauCeti.TypeDAStructure.isBounded_boxTypeD_of_lt`). It can then be paired in turn with type `A`
  modules and type `DA` bimodules whose operations do not vanish from any arity on.
* **Associativity.** The box tensor differential of the type `A` module `M ⊠ P` with `N`
  (`TauCeti.TypeDStructure.typeABoxDifferential`) is the box tensor differential
  `∂ φ = dM φ + φ ⬝ δ` of `M` with `P ⊠ N` (`TauCeti.TypeDStructure.boxDifferential`)
  (`TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_apply`, and
  `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule` when `dB` is a differential, so that
  `P ⊠ N` is a type `D` structure). This is also how the structure
  equation of `P ⊠ N` is proved: for `M = B`, the row of `dB δ + δ * δ` at a generator `p` is the
  square of the box tensor differential at `1 ⊗ p`, which vanishes because the box tensor
  differential of the type `A` module `B ⊠ P` with `N` squares to zero.
* **The box tensor product over the idempotents.** If each generator `y` of `P` carries a right
  idempotent `ιA (idemA y)` of `A` for which the operations are right linear
  (`TauCeti.TypeDAStructure.IsRightIdemCompatible`), and the idempotents of `A` are orthogonal,
  then `δ¹` of `P ⊠ N` never leads from a generator `(y, x)` with `idemA y = idem x` to one with
  `idemA y' ≠ idem x'` (`TauCeti.TypeDAStructure.boxCoeff_eq_zero_of_isRightIdemCompatible`). The
  elementary tensors of the second kind vanish over the idempotents, so restricting `P ⊠ N` to the
  matching generators gives the box tensor product `P ⊠_I N` over the idempotents, a type `D`
  structure over `B` (`TauCeti.TypeDAStructure.boxTensorTypeD`). The same holds for the box
  `φ ⊠ N` of any family of coefficient matrices from `Y` to `Y'` that is right linear over the
  idempotents (`TauCeti.IsRightIdemCompatibleFamily`,
  `TauCeti.boxMatrix_eq_zero_of_isRightIdemCompatibleFamily`), such as the coefficients of a
  homomorphism of type `DA` bimodules.
* **Balancing over the idempotents.** A bimodule is balanced over the idempotents
  (`TauCeti.TypeDAStructure.IsIdemBalanced`) when its operations see the first input through
  `ιA (idemA y) * a₁` and let an idempotent pass from one input to the next, as maps out of
  `P ⊗_I A ⊗_I ⋯ ⊗_I A` do. For such a bimodule, compatible with the right idempotents, the
  coefficient on `a₁, …, aₙ` is the sum over the paths `idemA y = w₀, …, wₙ = idemA y'` of
  idempotents of the coefficients on `ιA wᵢ₋₁ * aᵢ * ιA wᵢ`
  (`TauCeti.TypeDAStructure.IsIdemBalanced.sum_coeff_idem_mul_mul_idem`); this is how the identity
  bimodule acts as a right unit, in `TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor`.
* **The identity bimodule.** When the idempotents `ι s` of `A` are cycles summing to `1`, the
  identity bimodule `[I]` (`TauCeti.TypeDAStructure.identity`) has one generator at each
  idempotent and the single operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t`. If the idempotents are
  moreover orthogonal, the coefficients of `[I] ⊠ N` restricted to the generators `(idem x, x)` are
  those of `N`, and the other generators carry zero coefficients
  (`TauCeti.TypeDAStructure.boxCoeff_identity`). The identity bimodule is compatible with the
  right idempotents `s ↦ s` (`TauCeti.TypeDAStructure.isRightIdemCompatible_identity`), balanced
  over them (`TauCeti.TypeDAStructure.isIdemBalanced_identity`), strictly unital
  (`TauCeti.TypeDAStructure.isStrictlyUnital_identity`), and
  `[I] ⊠_I N` is `N`: its generators are the pairs `(idem x, x)`, with the idempotents and the
  coefficients of `N` (`TauCeti.TypeDAStructure.boxTensorTypeD_identity_idem`,
  `TauCeti.TypeDAStructure.boxTensorTypeD_identity_coeff`).

The tensor products in `M ⊠ P` and `P ⊠ N` are taken over `R` on the generators, as for the box
tensor differential of `TauCeti.LowDimTopology.Bordered.TypeA`; the elementary tensors `y ⊗ x` whose
idempotents do not match are among the generators of `P ⊠ N`, and they vanish in the tensor product
over the idempotents, which `P ⊠_I N` discards. The type `A` module `M ⊠ P` is built here from a
differential module `M`; for a general `A∞` module `M` whose operations vanish from some arity on it
is `TauCeti.TypeDAStructure.typeABoxModule`, in `TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA`,
and the associativity `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)` for such a module is
`TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule`, in
`TauCeti.LowDimTopology.Bordered.TypeA.Associativity`.

## Main definitions

* `TauCeti.TypeDAStructure`: a type `DA` bimodule, given by its generators, their idempotents and
  its coefficient matrices.
* `TauCeti.TypeDAStructure.boxModule`: the type `A` module `M ⊠ P`.
* `TauCeti.boxMatrix`: the box tensor product with `N` of a family of coefficient matrices, the
  sum over `k` of the family evaluated on the iterates `δᵏ` of `N`.
* `TauCeti.TypeDAStructure.boxCoeff` and `TauCeti.TypeDAStructure.boxTypeD`: the coefficient
  matrix of `P ⊠ N`, and `P ⊠ N` as a type `D` structure.
* `TauCeti.TypeDAStructure.IsRightIdemCompatible`: the operations of `P` are right linear over
  idempotents of `A` attached to its generators.
* `TauCeti.IsRightIdemCompatibleFamily`: a family of coefficient matrices is right linear over
  idempotents of `A` attached to its source and target generators.
* `TauCeti.TypeDAStructure.IsStrictlyUnital`: the operations of `P` with an idempotent input of `A`
  are those of a unit.
* `TauCeti.TypeDAStructure.IsIdemBalanced`: the operations of `P` are balanced over idempotents of
  `A` at the first input and between consecutive inputs.
* `TauCeti.TypeDAStructure.boxTensorTypeD`: the box tensor product `P ⊠_I N` over the idempotents.
* `TauCeti.TypeDAStructure.identity`: the identity bimodule `[I]`.
* `TauCeti.TypeDAStructure.restrict`: the restriction of a bimodule to generators closed under its
  operations.

## Main results

* `TauCeti.TypeDAStructure.map_boxCoeff_add_boxCoeff_mul_boxCoeff`: the structure equation of
  `P ⊠ N`.
* `TauCeti.TypeDAStructure.lt_of_boxCoeff_ne_zero`,
  `TauCeti.TypeDAStructure.isBounded_boxTypeD_of_lt` and
  `TauCeti.TypeDAStructure.isBounded_boxTensorTypeD_of_lt`: `P ⊠ N` and `P ⊠_I N` are bounded when
  `N` and `δ¹₁` of `P` increase heights.
* `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_apply` and
  `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule`: associativity,
  `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`, on row vectors and through the type `D` structure `P ⊠ N`.
* `TauCeti.TypeDAStructure.typeABoxDifferential_boxModule_single`: the box tensor differential of
  `B ⊠ P` sends the generator `1 ⊗ p` to the row of `P ⊠ N` at `p`.
* `TauCeti.TypeDAStructure.boxCoeff_eq_add_of_coeff_eq_zero`: for a bimodule whose operations
  vanish from arity three on, `δ¹(y ⊗ x) = δ¹₁(y) ⊗ x + ∑_z δ¹₂(y, δ x z) ⊗ z`.
* `TauCeti.boxMatrix_eq_zero_of_isRightIdemCompatibleFamily` and
  `TauCeti.TypeDAStructure.boxCoeff_eq_zero_of_isRightIdemCompatible`: the box of a compatible
  family, in particular `δ¹` of `P ⊠ N`, does not lead from a generator with matching idempotents
  to one without.
* `TauCeti.TypeDAStructure.boxCoeff_identity`: the coefficients of `[I] ⊠ N` are those of `N` on
  the generators `(idem x, x)` and zero on the others.
* `TauCeti.TypeDAStructure.IsIdemBalanced.sum_coeff_idem_mul_mul_idem`: a balanced bimodule reads
  its inputs between the idempotents of the paths from `idemA y` to `idemA y'`.
* `TauCeti.TypeDAStructure.isIdemBalanced_identity`: the identity bimodule is balanced over the
  idempotents.
* `TauCeti.TypeDAStructure.isStrictlyUnital_identity`: the identity bimodule is strictly unital.
* `TauCeti.TypeDAStructure.boxTensorTypeD_identity_coeff` and
  `TauCeti.TypeDAStructure.boxTensorTypeD_identity_idem`: `[I] ⊠_I N` is `N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (type `DA` bimodules over `𝔽₂`, the identity bimodule, and box tensor products of
  bimodules with modules and type `D` structures).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (type `DA` bimodules and the associativity of box tensor products).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-! ### The structure relations -/

section Relations

variable {Y : Type*}
  (coeff : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y B))

/-- The **composite terms** of the type `DA` structure relation of length `n`:
`∑_{i + j = n} δ_i(a₁, …, aᵢ) * δ_j(aᵢ₊₁, …, aₙ)`, the product of coefficient matrices. -/
noncomputable def typeDAComp [Fintype Y] (n : ℕ) (a : Fin n → A) : Matrix Y Y B :=
  ∑ k : Fin (n + 1), coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
    coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)

theorem typeDAComp_def [Fintype Y] (n : ℕ) (a : Fin n → A) :
    typeDAComp coeff n a =
      ∑ k : Fin (n + 1), coeff k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
        coeff (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) :=
  (rfl)

end Relations

/-! ### Right linearity over idempotents -/

/-- A family `φ` of coefficient matrices from `Y` to `Y'` is **compatible with right idempotents**
`idemA` on `Y` and `idemA'` on `Y'` when the maps `φ¹_{k+1}` it stands for are right linear over
the idempotents of `A`: in length zero the coefficient from `y` to `y'` vanishes unless `y` and
`y'` have the same right idempotent, and in positive length the coefficient to `y'` only sees the
last input through its summand `aₖ * ιA (idemA' y')`. For the coefficients of a type `DA` bimodule
`P`, with `idemA' = idemA`, this is `TauCeti.TypeDAStructure.IsRightIdemCompatible`; for
homomorphisms and homotopies of type `DA` bimodules it is the condition under which they act on
box tensor products over the idempotents. -/
structure IsRightIdemCompatibleFamily {Y Y' : Type*}
    (φ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B)) {T : Type*}
    (ιA : T → A) (idemA : Y → T) (idemA' : Y' → T) : Prop where
  /-- In length zero, the coefficients preserve the right idempotents. -/
  coeff_zero_eq_zero (a : Fin 0 → A) {y : Y} {y' : Y'} (h : idemA y ≠ idemA' y') :
    φ 0 a y y' = 0
  /-- The coefficient to `y'` in length `n + 1` only sees the summand `aₙ * ιA (idemA' y')` of its
  last input. -/
  coeff_update_last_mul (n : ℕ) (a : Fin (n + 1) → A) (y : Y) (y' : Y') :
    φ (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA' y'))) y y' =
      φ (n + 1) a y y'

namespace IsRightIdemCompatibleFamily

variable {Y Y' : Type*}
  {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)} {T : Type*}
  {ιA : T → A} {idemA : Y → T} {idemA' : Y' → T}

/-- The first condition of `TauCeti.IsRightIdemCompatibleFamily`, for a length that is `0`
only propositionally. -/
theorem coeff_eq_zero_of_eq_zero (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA') {j : ℕ}
    (hj : j = 0) (b : Fin j → A) {y : Y} {y' : Y'} (h : idemA y ≠ idemA' y') : φ j b y y' = 0 := by
  subst hj
  exact hφ.coeff_zero_eq_zero b h

/-- The second condition of `TauCeti.IsRightIdemCompatibleFamily`, for a positive length `j` and
the input at the index `j - 1`. -/
theorem coeff_update_mul_of_eq (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA') {j : ℕ}
    (b : Fin j → A) (i : Fin j) (hi : (i : ℕ) + 1 = j) (y : Y) (y' : Y') :
    φ j (Function.update b i (b i * ιA (idemA' y'))) y y' = φ j b y y' := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨i, hi.symm⟩
  obtain rfl : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
  exact hφ.coeff_update_last_mul m b y y'

end IsRightIdemCompatibleFamily

/-! ### Box tensor products of coefficient families -/

section BoxMatrix

variable {dA : A →ₗ[R] A} {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  {Y Y' : Type*} (φ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))
  (N : TypeDStructure dA ιA X)

/-- The **box tensor product of a family of coefficient matrices with a type `D` structure** `N`
over `A`. For matrices `φₖ(a₁, …, aₖ)` from `Y` to `Y'`, multilinear in the inputs and standing for
maps `φ¹_{k+1} : Y ⊗ A^{⊗ k} → B ⊗ Y'`, it is the matrix of `y ⊗ x ↦ ∑_k (φ¹_{k+1} ⊗ 1)(y ⊗ δᵏ x)`
on the generators `y ⊗ x`, written `(y, x)`: the coefficient from `(y, x)` to `(y', x')` is the
sum over `k` of the coefficient `y → y'` of `φₖ` evaluated on the iterate `δᵏ` of `N` from `x` to
`x'`. The sum is finite when `N` is bounded or `φ` vanishes from some arity on; otherwise this
`finsum` is `0` by convention. For the coefficients of a type `DA` bimodule `P` it is the
coefficient matrix of `P ⊠ N` (`TauCeti.TypeDAStructure.boxCoeff`). -/
noncomputable def boxMatrix : Matrix (Y × X) (Y' × X) B :=
  fun p q => ∑ᶠ k, PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1

theorem boxMatrix_apply (p : Y × X) (q : Y' × X) :
    boxMatrix φ N p q = ∑ᶠ k, PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  (rfl)

/-- The terms of `boxMatrix φ N` vanish from some length on when `N` is bounded or `φ` vanishes
from some arity on: some `K` makes `φₖ` vanish on the iterates `δᵏ` of `N` for all `k ≥ K`. -/
theorem exists_forall_lift_iteratedCoeff_eq_zero (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0) :
    ∃ K, ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (φ k) (N.iteratedCoeff k x x') = 0 := by
  rcases hφ with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun k hk x x' => by rw [hK k hk, map_zero]⟩
  · exact ⟨K, fun k hk x x' => by rw [hK k hk, map_zero, LinearMap.zero_apply]⟩

/-- **The box of a family as a finite sum.** When the terms of length at least `K` vanish, the
entries of `boxMatrix φ N` are the sums over the lengths `k < K`. -/
theorem boxMatrix_eq_sum {K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (φ k) (N.iteratedCoeff k x x') = 0)
    (p : Y × X) (q : Y' × X) :
    boxMatrix φ N p q =
      ∑ k ∈ range K, PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Function.mem_support] at hk
  simp only [coe_range, Set.mem_Iio]
  by_contra hlt
  exact hk (by simp only [hK k (not_lt.mp hlt), Matrix.zero_apply])

/-- The terms of `boxMatrix φ N` vanish from some length on when `N` is bounded or `φ` vanishes
from some arity on. -/
private theorem finite_support_boxMatrix (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0)
    (p : Y × X) (q : Y' × X) :
    (Function.support fun k =>
      PiTensorProduct.lift (φ k) (N.iteratedCoeff k p.2 q.2) p.1 q.1).Finite := by
  obtain ⟨K, hK⟩ := exists_forall_lift_iteratedCoeff_eq_zero φ N hφ
  refine (Set.finite_Iio K).subset fun k hk => ?_
  by_contra hlt
  exact hk (by simp only [hK k (not_lt.mp hlt), Matrix.zero_apply])

/-- Boxing with `N` is additive in the family, when `N` is bounded or both families vanish from
some arity on. -/
theorem boxMatrix_add
    (ψ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))
    (hφ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → φ k = 0)
    (hψ : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → ψ k = 0) :
    boxMatrix (fun k => φ k + ψ k) N = boxMatrix φ N + boxMatrix ψ N := by
  ext p q
  simp only [boxMatrix_apply, map_add, LinearMap.add_apply, Matrix.add_apply]
  exact finsum_add_distrib (finite_support_boxMatrix φ N hφ p q)
    (finite_support_boxMatrix ψ N hψ p q)

/-- Entries of boxes of two families agree when the entries of the families do: if the entry of
`φ` from `e i` to `e' j` is that of `ψ` from `i` to `j`, then so is the entry of `φ ⊠ N` from
`(e i, x)` to `(e' j, x')`. -/
theorem boxMatrix_apply_congr {Z Z' : Type*}
    (ψ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Z Z' B))
    (e : Z → Y) (e' : Z' → Y') (h : ∀ k a i j, φ k a (e i) (e' j) = ψ k a i j) (i : Z) (j : Z')
    (x x' : X) : boxMatrix φ N (e i, x) (e' j, x') = boxMatrix ψ N (i, x) (j, x') := by
  refine finsum_congr fun k => ?_
  generalize N.iteratedCoeff k x x' = t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a => simp only [map_smul, PiTensorProduct.lift.tprod, Matrix.smul_apply, h]
  | add t t' ht ht' => simp only [map_add, Matrix.add_apply, ht, ht']

/-- If the coefficients of `φ` from `y` lie in the summand of `ι y` on the left, so do those of
`φ ⊠ N` from `(y, x)`. -/
theorem idem_mul_boxMatrix {ι : Y → B} (h : ∀ k a y y', ι y * φ k a y y' = φ k a y y')
    (p : Y × X) (q : Y' × X) : ι p.1 * boxMatrix φ N p q = boxMatrix φ N p q := by
  refine mul_finsum_of_forall fun k => ?_
  generalize N.iteratedCoeff k p.2 q.2 = t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, PiTensorProduct.lift.tprod, Matrix.smul_apply, mul_smul_comm, h]
  | add t t' ht ht' => simp only [map_add, Matrix.add_apply, mul_add, ht, ht']

/-- If the coefficients of `φ` to `y'` lie in the summand of `ι' y'` on the right, so do those of
`φ ⊠ N` to `(y', x')`. -/
theorem boxMatrix_mul_idem {ι' : Y' → B} (h : ∀ k a y y', φ k a y y' * ι' y' = φ k a y y')
    (p : Y × X) (q : Y' × X) : boxMatrix φ N p q * ι' q.1 = boxMatrix φ N p q := by
  refine finsum_mul_of_forall fun k => ?_
  generalize N.iteratedCoeff k p.2 q.2 = t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, PiTensorProduct.lift.tprod, Matrix.smul_apply, smul_mul_assoc, h]
  | add t t' ht ht' => simp only [map_add, Matrix.add_apply, add_mul, ht, ht']

/-- **The box of a compatible family does not leave the generators with matching idempotents.**
If `φ` is compatible with right idempotents `idemA` and `idemA'` and the idempotents of `A` are
orthogonal, the coefficient of `φ ⊠ N` from a generator `(y, x)` with `idemA y = idem x` to a
generator `(y', x')` with `idemA' y' ≠ idem x'` vanishes. -/
theorem boxMatrix_eq_zero_of_isRightIdemCompatibleFamily {idemA : Y → T} {idemA' : Y' → T}
    (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA') (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    {p : Y × X} {q : Y' × X} (hp : idemA p.1 = N.idem p.2) (hq : idemA' q.1 ≠ N.idem q.2) :
    boxMatrix φ N p q = 0 := by
  rw [boxMatrix_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  cases k with
  | zero =>
    -- `δ⁰` is the identity, and `φ₀` preserves right idempotents.
    rw [N.iteratedCoeff_zero]
    split_ifs with hx
    · rw [PiTensorProduct.lift.tprod]
      exact hφ.coeff_zero_eq_zero _ fun h' => hq (h'.symm.trans (hp.trans (congrArg N.idem hx)))
    · rw [map_zero, Matrix.zero_apply]
  | succ n =>
    -- The last coefficient of each path ends at `x'`, so it lies in `A * ιA (idem x')`, which
    -- `ιA (idemA' y')` annihilates on the right.
    rw [N.lift_iteratedCoeff, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_filter] at hr
    rw [← hφ.coeff_update_last_mul, MultilinearMap.map_coord_zero _ (Fin.last n),
      Matrix.zero_apply]
    simp only [Function.update_self, Fin.succ_last, hr.2.2]
    rw [← N.coeff_mul_idem, mul_assoc, hιA _ _ (Ne.symm hq), mul_zero]

end BoxMatrix

variable (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) {S : Type*} (ιB : S → B) (Y : Type*) [Fintype Y]

/-- A **type `DA` bimodule** `^B P_A`, of type `D` over the differential algebra `(B, dB)` with
idempotents `ιB` and of type `A` over the differential algebra `(A, dA)`, in a basis of generators
`Y`. Each generator `y` lies in the summand of the idempotent `ιB (idem y)`, and the operation
`δ¹_{n+1}(y, a₁, …, aₙ) = ∑ y', coeff n a y y' ⊗ y'` has coefficient matrix `coeff n a`,
multilinear in `a`. The structure relations say that the composite terms `TauCeti.typeDAComp`,
the entrywise differential `dB` of `coeff n a`, the differential terms
`TauCeti.ungradedStasheffDiff` and the product terms `TauCeti.ungradedStasheffMul` sum to zero;
over a ring of characteristic two they need no signs. -/
@[ext]
structure TypeDAStructure where
  /-- The idempotent of `B` of each generator. -/
  idem : Y → S
  /-- The coefficient matrices: `δ¹_{n+1}(y, a₁, …, aₙ) = ∑ y', coeff n a y y' ⊗ y'`. -/
  coeff : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y B)
  /-- The coefficients from `y` lie in the summand of the idempotent of `y` on the left. -/
  idem_mul_coeff (n : ℕ) (a : Fin n → A) (y y' : Y) : ιB (idem y) * coeff n a y y' = coeff n a y y'
  /-- The coefficients to `y'` lie in the summand of the idempotent of `y'` on the right. -/
  coeff_mul_idem (n : ℕ) (a : Fin n → A) (y y' : Y) :
    coeff n a y y' * ιB (idem y') = coeff n a y y'
  /-- The type `DA` structure relation of length `n`. -/
  stasheff (n : ℕ) (a : Fin n → A) :
    typeDAComp coeff n a + (coeff n a).map dB + ungradedStasheffDiff coeff dA n a +
      ungradedStasheffMul coeff n a = 0

namespace TypeDAStructure

variable {dA dB ιB Y}

/-- A coefficient matrix of `P` only depends on the length and the entries of its tuple of
inputs. -/
theorem coeff_congr (P : TypeDAStructure dA dB ιB Y) {m n : ℕ} (h : m = n) {b : Fin m → A}
    {a : Fin n → A} (hab : ∀ l, b l = a (Fin.cast h l)) : P.coeff m b = P.coeff n a := by
  subst h
  exact congrArg _ (funext hab)

/-! ### Restriction to generators closed under the operations -/

section Restrict

variable (P : TypeDAStructure dA dB ιB Y) (p : Y → Prop) [DecidablePred p]

/-- The **restriction** of a type `DA` bimodule `P` to the generators satisfying `p`, when no
operation of `P` leads from a generator satisfying `p` to one that does not: the generators
`{y // p y}` span a type `DA` bimodule with the idempotents and the coefficients of `P`. The
structure relations survive because the matrix products of the composite terms from such a
generator to another only pass through generators satisfying `p`. This is the type `DA`
counterpart of `TauCeti.TypeDStructure.restrict`. -/
def restrict (hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0) :
    TypeDAStructure dA dB ιB {y // p y} where
  idem y := P.idem y
  coeff n := (Matrix.submatrixLinearMap R Subtype.val Subtype.val).compMultilinearMap (P.coeff n)
  idem_mul_coeff n a y y' := by
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply] using P.idem_mul_coeff n a y y'
  coeff_mul_idem n a y y' := by
    simpa only [LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
      Matrix.submatrix_apply] using P.coeff_mul_idem n a y y'
  stasheff n a := by
    ext y y'
    have h := congrFun (congrFun (P.stasheff n a) y) y'
    -- The composite terms through generators not satisfying `p` vanish.
    have hcomp : typeDAComp (fun k => (Matrix.submatrixLinearMap R
        (Subtype.val : {y // p y} → Y) Subtype.val).compMultilinearMap (P.coeff k)) n a y y' =
        typeDAComp P.coeff n a y y' := by
      simp only [typeDAComp_def, Matrix.sum_apply, LinearMap.compMultilinearMap_apply,
        Matrix.submatrixLinearMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.submatrix_val_mul_of_forall _ _ _ fun i j hi hj => hp _ _ i j hi hj,
        Matrix.submatrix_apply]
    have hmul : ungradedStasheffMul (fun k => (Matrix.submatrixLinearMap R
        (Subtype.val : {y // p y} → Y) Subtype.val).compMultilinearMap (P.coeff k)) n a y y' =
        ungradedStasheffMul P.coeff n a y y' := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [ungradedStasheffMul_succ, Matrix.sum_apply, LinearMap.compMultilinearMap_apply,
          Matrix.submatrixLinearMap_apply, Matrix.submatrix_apply]
    simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.map_apply, hcomp, hmul,
      ungradedStasheffDiff_def, Matrix.sum_apply, LinearMap.compMultilinearMap_apply,
      Matrix.submatrixLinearMap_apply, Matrix.submatrix_apply] using h

variable {p} {hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0}

@[simp]
theorem restrict_idem (y : {y // p y}) : (P.restrict p hp).idem y = P.idem y :=
  (rfl)

@[simp]
theorem restrict_coeff (n : ℕ) (a : Fin n → A) (y y' : {y // p y}) :
    (P.restrict p hp).coeff n a y y' = P.coeff n a y y' := by
  simp only [restrict, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply]

end Restrict

/-! ### The type `A` module `M ⊠ P` -/

section BoxModule

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M]

/-- The differential part of the operations of `M ⊠ P`: `m₁` contributes `dM` on each entry. -/
private noncomputable def diffAct (dM : M →ₗ[R] M) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (dM.compLeft Y)
  | _ + 1 => 0

omit [Fintype Y] in
private theorem diffAct_apply (dM : M →ₗ[R] M) (n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    diffAct (Y := Y) dM n a ψ = if n = 0 then fun y => dM (ψ y) else 0 := by
  cases n <;> rfl

omit [Fintype Y] in
private theorem diffAct_succ (dM : M →ₗ[R] M) (n : ℕ) : diffAct (A := A) (Y := Y) dM (n + 1) = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun ψ => by
    rw [diffAct_apply, ite_eq_right n.succ_ne_zero, zero_apply, LinearMap.zero_apply]

variable (P : TypeDAStructure dA dB ιB Y)

/-- The operations of `M ⊠ P`. -/
private noncomputable def boxAct (dM : M →ₗ[R] M) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M) :=
  diffAct dM n + (continuationMapₗ R M Y Y).compMultilinearMap (P.coeff n)

private theorem boxAct_apply (dM : M →ₗ[R] M) (n : ℕ) (a : Fin n → A) (ψ : Y → M) :
    P.boxAct dM n a ψ =
      (if n = 0 then fun y => dM (ψ y) else 0) + continuationMap R M (P.coeff n a) ψ := by
  rw [boxAct, add_apply, LinearMap.add_apply, diffAct_apply, LinearMap.compMultilinearMap_apply,
    continuationMapₗ_apply]

/-- The operation `m_{n+1}` of `M ⊠ P`, `n ≥ 1`, is right multiplication by `δₙ`. -/
private theorem boxAct_apply_of_ne_zero (dM : M →ₗ[R] M) {n : ℕ} (hn : n ≠ 0) (a : Fin n → A)
    (ψ : Y → M) : P.boxAct dM n a ψ = continuationMap R M (P.coeff n a) ψ := by
  rw [boxAct_apply, ite_eq_right hn, zero_add]

/-- The composite terms of the `A∞` relations of `M ⊠ P`: the composites of the products with
`δᵢ` and `δⱼ` give the composite terms of the type `DA` relation, the differential of `M` after
`m_{n+1}` gives `dM ψ ⬝ δₙ + ψ ⬝ dB δₙ` by the Leibniz rule, and the differential before `m_{n+1}`
gives `dM ψ ⬝ δₙ` once more. -/
private theorem ungradedStasheffComp_boxAct {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule dB dM)
    (n : ℕ) (a : Fin n → A) (φ : Y → M) :
    ungradedStasheffComp (P.boxAct dM) n a φ =
      continuationMap R M (typeDAComp P.coeff n a) φ +
        continuationMap R M ((P.coeff n a).map dB) φ +
        (continuationMap R M (P.coeff n a) (fun y => dM (φ y)) +
          continuationMap R M (P.coeff n a) (fun y => dM (φ y))) := by
  -- The composite of `m_{k+1}` followed by `m_{n-k+1}`, split into its three parts.
  have hterm (k : ℕ) (b : Fin k → A) (c : Fin (n - k) → A) :
      P.boxAct dM (n - k) c (P.boxAct dM k b φ) =
        (if n - k = 0 then fun y => dM (P.boxAct dM k b φ y) else 0) +
        (continuationMap R M (P.coeff (n - k) c) (if k = 0 then fun y => dM (φ y) else 0) +
          continuationMap R M (P.coeff k b * P.coeff (n - k) c) φ) := by
    rw [boxAct_apply P dM (n - k)]
    congr 1
    rw [boxAct_apply P dM k, map_add, continuationMap_matMul, LinearMap.comp_apply]
  -- Only the last composite has `m₁` outside.
  have hlast : ∑ k : Fin (n + 1), (if n - (k : ℕ) = 0 then
        fun y => dM (P.boxAct dM k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) φ y) else 0) =
      fun y => dM (P.boxAct dM n a φ y) := by
    rw [Finset.sum_eq_single (Fin.last n) (fun k _ hk => ite_eq_right (by
      have := Fin.val_lt_last hk; omega)) (by simp),
      ite_eq_left (by simp), boxAct_apply, boxAct_apply,
      multilinearFamily_congr P.coeff (Fin.val_last n), Fin.val_last]
    exact fun l => congrArg a (Fin.ext (by simp))
  -- Only the first composite has `m₁` inside.
  have hfirst : ∑ k : Fin (n + 1),
      continuationMap R M (P.coeff (n - k) fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)
        (if (k : ℕ) = 0 then fun y => dM (φ y) else 0) =
      continuationMap R M (P.coeff n a) (fun y => dM (φ y)) := by
    rw [Finset.sum_eq_single 0 (fun k _ hk => by
      rw [ite_eq_right (Fin.val_ne_zero_iff.mpr hk), map_zero]) (by simp),
      ite_eq_left (Fin.val_zero _), multilinearFamily_congr P.coeff (n := n) (by simp)]
    exact fun l => congrArg a (Fin.ext (by rw [Fin.val_cast]; simp))
  -- The Leibniz rule for `dM (ψ ⬝ δₙ)`.
  have hdM : (fun y => dM (P.boxAct dM n a φ y)) =
      continuationMap R M (P.coeff n a) (fun y => dM (φ y)) +
        continuationMap R M ((P.coeff n a).map dB) φ := by
    funext y
    rw [boxAct_apply, Pi.add_apply, map_add, hM.map_continuationMap, Pi.add_apply]
    split_ifs
    · rw [hM.map_map, zero_add]
    · rw [Pi.zero_apply, map_zero, zero_add]
  rw [ungradedStasheffComp_def, Finset.sum_congr rfl fun (k : Fin (n + 1)) _ => hterm k _ _,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hlast, hfirst, hdM, typeDAComp_def,
    continuationMap_sum, LinearMap.sum_apply]
  abel

variable [CharP R 2]

/-- **The box tensor product `M ⊠ P` of a differential module with a type `DA` bimodule.** For a
differential right `B`-module `(M, dM)` and a type `DA` bimodule `P = ^B P_A`, the row
vectors `Y → M`, standing for `∑ y, ψ y ⊗ y`, form an `A∞` right module over `A` with operations
`m₁ ψ = dM ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a₁, …, aₙ) = ψ ⬝ δₙ(a₁, …, aₙ)` for `n ≥ 1`, over a ring
of characteristic two. -/
noncomputable def boxModule {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule dB dM) :
    UngradedAInfinityRightModule dA (Y → M) where
  act := P.boxAct dM
  stasheff n a φ := by
    -- The `A∞` relations are the type `DA` structure relations, multiplied on the left by `φ`:
    -- the two terms `dM φ ⬝ δₙ` from `m₁` acting before and after `m_{n+1}` cancel, and the
    -- Leibniz rule turns `dM (φ ⬝ δₙ)` into the differential term `φ ⬝ dB δₙ`.
    have hcomp := P.ungradedStasheffComp_boxAct hM n a φ
    have hdiff : ungradedStasheffDiff (P.boxAct dM) dA n a φ =
        continuationMap R M (ungradedStasheffDiff P.coeff dA n a : Matrix Y Y B) φ := by
      rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def, continuationMap_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun l _ => P.boxAct_apply_of_ne_zero dM l.pos.ne' _ _
    have hmul : ungradedStasheffMul (P.boxAct dM) n a φ =
        continuationMap R M (ungradedStasheffMul P.coeff n a : Matrix Y Y B) φ := by
      cases n with
      | zero => simp
      | succ n =>
        rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ, continuationMap_sum,
          LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun l _ => P.boxAct_apply_of_ne_zero dM l.pos.ne' _ _
    rw [hcomp, hdiff, hmul, add_self_eq_zero_of_charTwo R, add_zero]
    calc _ = continuationMap R M (typeDAComp P.coeff n a + (P.coeff n a).map dB +
          ungradedStasheffDiff P.coeff dA n a + ungradedStasheffMul P.coeff n a) φ := by
          simp only [continuationMap_add, LinearMap.add_apply]
      _ = 0 := by rw [P.stasheff, continuationMap_zero, LinearMap.zero_apply]

end BoxModule

/-! ### The type `D` structure `P ⊠ N` -/

section BoxTypeD

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (P : TypeDAStructure dA dB ιB Y) (N : TypeDStructure dA ιA X)

/-- The **coefficient matrix of the box tensor product** `P ⊠ N` of a type `DA` bimodule with a
type `D` structure, on the generators `y ⊗ x` written `(y, x)`:
`δ¹ (y ⊗ x) = ∑_k (δ¹_{k+1} ⊗ 1) (y ⊗ δᵏ x)`, so the coefficient from `(y, x)` to `(y', x')` is the
sum over `k` of the coefficient `y → y'` of `δ¹_{k+1}` evaluated on the iterate `δᵏ` from `x` to
`x'`. It is the box `TauCeti.boxMatrix` of the coefficient family of `P` with `N`. The sum is
finite when `N` is bounded or the operations of `P` vanish from some arity on; otherwise this
`finsum` is `0` by convention. -/
noncomputable def boxCoeff : Matrix (Y × X) (Y × X) B :=
  boxMatrix P.coeff N

theorem boxCoeff_apply (p q : Y × X) :
    P.boxCoeff N p q = ∑ᶠ k, PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  (rfl)

theorem boxCoeff_eq_boxMatrix : P.boxCoeff N = boxMatrix P.coeff N :=
  (rfl)

/-- When the terms of length at least `K` vanish, the coefficients of `P ⊠ N` are the sums over the
lengths `k < K`. -/
theorem boxCoeff_eq_sum {K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x x') = 0)
    (p q : Y × X) :
    P.boxCoeff N p q =
      ∑ k ∈ range K, PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 :=
  boxMatrix_eq_sum P.coeff N hK p q

theorem idem_mul_boxCoeff (p q : Y × X) : ιB (P.idem p.1) * P.boxCoeff N p q = P.boxCoeff N p q :=
  idem_mul_boxMatrix P.coeff N (ι := fun y => ιB (P.idem y)) P.idem_mul_coeff p q

theorem boxCoeff_mul_idem (p q : Y × X) : P.boxCoeff N p q * ιB (P.idem q.1) = P.boxCoeff N p q :=
  boxMatrix_mul_idem P.coeff N (ι' := fun y => ιB (P.idem y)) P.coeff_mul_idem p q

/-- **The coefficients of `P ⊠ N` for a differential bimodule.** If `δ¹_{k+1}` vanishes for
`k ≥ 2`, the coefficient from `(y, x)` to `(y', z)` is the `(y, y')` entry of `δ₀` if `x = z`, plus
that of `δ₁(δ x z)`: `δ¹(y ⊗ x) = δ¹₁(y) ⊗ x + ∑_z δ¹₂(y, δ x z) ⊗ z`. -/
theorem boxCoeff_eq_add_of_coeff_eq_zero (hP : ∀ k, 2 ≤ k → P.coeff k = 0) (y y' : Y) (x z : X) :
    P.boxCoeff N (y, x) (y', z) =
      (if x = z then P.coeff 0 ![] y y' else 0) + P.coeff 1 ![N.coeff x z] y y' := by
  have hK : ∀ k, 2 ≤ k → ∀ x x', PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x x') = 0 :=
    fun k hk _ _ => by rw [hP k hk, map_zero, LinearMap.zero_apply]
  have hvec : (fun _ : Fin 1 => N.coeff x z) = ![N.coeff x z] :=
    funext fun l => by rw [Fin.fin_one_eq_zero l, Matrix.cons_val_zero]
  rw [P.boxCoeff_eq_sum N hK]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, N.iteratedCoeff_zero,
    N.iteratedCoeff_one, PiTensorProduct.lift.tprod, hvec, apply_ite, Matrix.ite_apply, map_zero,
    Matrix.zero_apply, Subsingleton.elim Fin.elim0 ![]]

/-- **The coefficients of `P ⊠ N` increase a height.** Suppose that the coefficients of `N`
strictly increase a height `h` on its generators and that those of `δ¹₁` of `P` strictly increase
a height `g` on its generators. Then a nonzero coefficient of `P ⊠ N` from `(y, x)` to `(y', x')`
strictly increases the height `(c + 1) h(x) + g(y)`, where `c` is the largest value of `g`: such a
coefficient comes either from `δ¹₁` of `P` with `x' = x`, raising `g`, or from a nonzero iterate
`δᵏ` of `N` with `k ≥ 1`, raising `h`. -/
theorem lt_of_boxCoeff_ne_zero (g : Y → ℕ) (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y')
    (h : X → ℕ) (hh : ∀ x x', N.coeff x x' ≠ 0 → h x < h x') {p q : Y × X}
    (hpq : P.boxCoeff N p q ≠ 0) :
    (univ.sup g + 1) * h p.2 + g p.1 < (univ.sup g + 1) * h q.2 + g q.1 := by
  obtain ⟨k, hk⟩ : ∃ k, PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k p.2 q.2) p.1 q.1 ≠ 0 :=
    not_forall.mp fun h0 => hpq (finsum_eq_zero_of_forall_eq_zero h0)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- `δ⁰` is the identity, so `x` stays put while `δ¹₁` of `P` raises `g`.
    rw [N.iteratedCoeff_zero] at hk
    split_ifs at hk with hx
    · rw [PiTensorProduct.lift.tprod] at hk
      rw [hx]
      have := hg _ _ _ hk
      omega
    · rw [map_zero, Matrix.zero_apply] at hk
      exact absurd rfl hk
  · -- A nonzero iterate `δᵏ` with `k ≥ 1` raises `h`, which outweighs any change of `g`.
    have hN : N.iteratedCoeff k p.2 q.2 ≠ 0 := fun h0 => hk (by
      rw [h0, map_zero, Matrix.zero_apply])
    have h₁ : (univ.sup g + 1) * (h p.2 + 1) ≤ (univ.sup g + 1) * h q.2 :=
      Nat.mul_le_mul_left _ (by have := N.add_le_of_iteratedCoeff_ne_zero h hh hN; omega)
    have h₂ := Finset.le_sup (f := g) (Finset.mem_univ p.1)
    rw [mul_add, mul_one] at h₁
    omega

end BoxTypeD

/-! ### Associativity -/

section Associativity

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  {M : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [SMulCommClass R Bᵐᵒᵖ M]
  [IsScalarTower R Bᵐᵒᵖ M] [CharP R 2] {dM : M →ₗ[R] M}
  (P : TypeDAStructure dA dB ιB Y) (N : TypeDStructure dA ιA X)

private theorem boxModule_act (hM : IsUngradedDGRightModule dB dM) (n : ℕ) :
    (P.boxModule hM).act n = P.boxAct dM n :=
  (rfl)

/-- The operations of `M ⊠ P`: `m₁ ψ = dM ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a) = ψ ⬝ δₙ(a)`, `n ≥ 1`. -/
@[simp]
theorem boxModule_act_apply (hM : IsUngradedDGRightModule dB dM) (n : ℕ) (a : Fin n → A)
    (ψ : Y → M) :
    (P.boxModule hM).act n a ψ =
      (if n = 0 then fun y => dM (ψ y) else 0) + continuationMap R M (P.coeff n a) ψ :=
  P.boxAct_apply dM n a ψ

/-- The operation `m_{n+1}` of `M ⊠ P`, `n ≥ 1`, vanishes when `δ¹_{n+1}` does. -/
theorem boxModule_act_eq_zero (hM : IsUngradedDGRightModule dB dM) {n : ℕ} (hn : n ≠ 0)
    (hP : P.coeff n = 0) : (P.boxModule hM).act n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun ψ => by
    simp only [boxModule_act, P.boxAct_apply_of_ne_zero dM hn, hP, zero_apply,
      continuationMap_zero, LinearMap.zero_apply]

/-- The operations of `M ⊠ P` vanish from arity `K + 1` on when those of `P` vanish from arity `K`
on. -/
theorem boxModule_act_eq_zero_of_le (hM : IsUngradedDGRightModule dB dM) {K : ℕ}
    (hK : ∀ k, K ≤ k → P.coeff k = 0) : ∀ k, K + 1 ≤ k → (P.boxModule hM).act k = 0 :=
  fun k hk => P.boxModule_act_eq_zero hM (by omega) (hK k (by omega))

/-- The operations of `M ⊠ P` vanish from some arity on when those of `P` do. -/
theorem exists_forall_ge_boxModule_act_eq_zero (hM : IsUngradedDGRightModule dB dM)
    (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) : ∃ K, ∀ k, K ≤ k → (P.boxModule hM).act k = 0 :=
  let ⟨K, hK⟩ := hP
  ⟨K + 1, P.boxModule_act_eq_zero_of_le hM hK⟩

/-- Evaluating the operations of `M ⊠ P` on a tensor: the differential of `M` on the empty tensor,
and the action of `δ¹_{n+1}` evaluated on the tensor. -/
private theorem lift_boxModule_act (hM : IsUngradedDGRightModule dB dM) (n : ℕ) (x z : X)
    (ψ : Y → M) :
    PiTensorProduct.lift ((P.boxModule hM).act n) (N.iteratedCoeff n x z) ψ =
      (if n = 0 ∧ x = z then fun y => dM (ψ y) else 0) +
        continuationMap R M (PiTensorProduct.lift (P.coeff n) (N.iteratedCoeff n x z)) ψ := by
  have hL : PiTensorProduct.lift ((continuationMapₗ R M Y Y).compMultilinearMap (P.coeff n)) =
      continuationMapₗ R M Y Y ∘ₗ PiTensorProduct.lift (P.coeff n) :=
    PiTensorProduct.ext (MultilinearMap.ext fun a => by simp)
  rw [boxModule_act, boxAct, map_add, hL, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.comp_apply, continuationMapₗ_apply]
  congr 1
  cases n with
  | zero =>
    rw [N.iteratedCoeff_zero]
    by_cases hxz : x = z
    · rw [ite_eq_left hxz, PiTensorProduct.lift.tprod, ite_eq_left ⟨rfl, hxz⟩, diffAct_apply,
        ite_eq_left rfl]
    · rw [ite_eq_right hxz, map_zero, ite_eq_right fun h => hxz h.2, LinearMap.zero_apply]
  | succ n =>
    rw [ite_eq_right fun h => Nat.succ_ne_zero n h.1, diffAct_succ, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]

/-- Under either boundedness hypothesis, a single length `K ≥ 1` bounds both the nonzero operations
of the matrix module of `M ⊠ P` along the coefficients of `N` and the nonzero terms of the
coefficients of `P ⊠ N`. -/
private theorem exists_bound (hM : IsUngradedDGRightModule dB dM)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    ∃ K, 1 ≤ K ∧
      (∀ n, K ≤ n → ((P.boxModule hM).matrixAct X n fun _ => N.coeff) = 0) ∧
      ∀ k, K ≤ k → ∀ x x', PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x x') = 0 := by
  rcases h with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    refine ⟨K + 1, by omega, fun n hn => ?_, fun k hk x x' => by rw [hK k (by omega), map_zero]⟩
    exact N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n (by omega)) fun _ => Or.inl rfl
  · refine ⟨K + 1, by omega, fun n hn => ?_, fun k hk x x' => by
      rw [hK k (by omega), map_zero, LinearMap.zero_apply]⟩
    rw [(P.boxModule hM).matrixAct_eq_zero_of_act_eq_zero X
      (P.boxModule_act_eq_zero_of_le hM hK n hn), zero_apply]

/-- **Associativity of the box tensor product, on row vectors.** For a differential right
`B`-module `(M, dM)`, a type `DA` bimodule `P = ^B P_A` and a type `D` structure `N` over
`A`, one of `N` and `P` bounded, the box tensor differential of the type `A` module `M ⊠ P` with
`N` is the box tensor differential `∂ = dM + · ⬝ δ` of `M` with `P ⊠ N`: on a row vector `φ`,
standing for `∑ m ⊗ y ⊗ x` with coefficients `φ x y`,
`∂ φ = dM φ + φ ⬝ (P ⊠ N)` at the generator `y' ⊗ z`. -/
theorem typeABoxDifferential_boxModule_apply (hM : IsUngradedDGRightModule dB dM)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.boxModule hM) φ z y' =
      dM (φ z y') + continuationMap R M (P.boxCoeff N) (fun p => φ p.2 p.1) (y', z) := by
  obtain ⟨K, hK1, hKm, hKl⟩ := P.exists_bound N hM h
  rw [N.typeABoxDifferential_apply_eq_sum_lift_iteratedCoeff _ hKm, Finset.sum_apply]
  simp only [Finset.sum_apply, P.lift_boxModule_act N hM, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  · -- Only the empty path from `z` to itself contributes the differential of `M`.
    rw [Finset.sum_eq_single 0 (fun n _ hn => Finset.sum_eq_zero fun x _ => by
      rw [ite_eq_right fun h => hn h.1, Pi.zero_apply])
        (fun h => (h (Finset.mem_range.mpr hK1)).elim),
      Finset.sum_eq_single z (fun x _ hx => by
        rw [ite_eq_right fun h => hx h.2, Pi.zero_apply])
        (by simp), ite_eq_left ⟨rfl, rfl⟩]
  · rw [continuationMap_apply (R := R) (M := M) (P.boxCoeff N), Fintype.sum_prod_type]
    have hL (k : ℕ) (x : X) :
        continuationMap R M (PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x z)) (φ x) y' =
          ∑ y, op (PiTensorProduct.lift (P.coeff k) (N.iteratedCoeff k x z) y y') • φ x y :=
      continuationMap_apply (R := R) (M := M) _ _ _
    simp only [P.boxCoeff_eq_sum N hKl, Finset.op_sum, Finset.sum_smul, hL]
    -- Reorder the sum `∑ k, ∑ x, ∑ y` over lengths `k`, sources `x` and generators `y` of `P` into
    -- `∑ y, ∑ x, ∑ k`: swap the outer `k` and `x`, then `k` and `y` under `x`, then the outer
    -- `x` and `y`.
    exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)).trans
      Finset.sum_comm

/-- **The box tensor differential of `B ⊠ P` on a generator.** For the type `A` module `B ⊠ P` of
the differential algebra `B` over itself, the box tensor differential with `N` sends the generator
`1 ⊗ p` of `B ⊠ (P ⊠ N)`, the row vector supported at `p` with value `1`, to the row of the
coefficient matrix of `P ⊠ N` at `p`. -/
theorem typeABoxDifferential_boxModule_single [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (p : Y × X) :
    N.typeABoxDifferential (P.boxModule hdB.isUngradedDGRightModule)
        (fun x y => Pi.single (M := fun _ : Y × X => B) p 1 (y, x)) =
      fun x y => P.boxCoeff N p (y, x) := by
  funext x y
  rw [P.typeABoxDifferential_boxModule_apply N _ hN]
  simp only [Prod.mk.eta]
  rw [continuationMap_single_apply (R := R) (M := B) (P.boxCoeff N), op_smul_eq_mul, one_mul]
  rcases eq_or_ne (y, x) p with hp | hp
  · rw [hp, Pi.single_eq_same, hdB.map_one, zero_add]
  · rw [Pi.single_eq_of_ne hp, map_zero, zero_add]

/-- **The structure equation of `P ⊠ N`.** If `dB` is a differential, over a ring of characteristic
two, and `N` is bounded or the operations of `P` vanish from some arity on, the coefficient matrix
`δ` of `P ⊠ N` satisfies `dB δ + δ * δ = 0`. -/
theorem map_boxCoeff_add_boxCoeff_mul_boxCoeff (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxCoeff N).map dB + P.boxCoeff N * P.boxCoeff N = 0 := by
  classical
  -- The row of `δ` at `p` is the box tensor differential of the generator `1 ⊗ p` of
  -- `B ⊠ (P ⊠ N)`, which by associativity is the box tensor differential of the type `A` module
  -- `B ⊠ P` with `N`. That differential squares to zero, and its square at `1 ⊗ p` is the row at
  -- `p` of `dB δ + δ * δ`.
  have hB := hdB.isUngradedDGRightModule
  have hsq (φ : X → Y → B) : N.typeABoxDifferential (P.boxModule hB)
      (N.typeABoxDifferential (P.boxModule hB) φ) = 0 := by
    rcases h with hN | hP
    · exact N.typeABoxDifferential_typeABoxDifferential_of_isBounded _ hN φ
    · obtain ⟨K, hK⟩ := P.exists_forall_ge_boxModule_act_eq_zero hB hP
      exact N.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero _ hK φ
  ext p₀ q₀
  -- The box tensor differential of the generator `1 ⊗ p₀` is the row of `δ` at `p₀`.
  set e : X → Y → B := fun x y => Pi.single (M := fun _ : Y × X => B) p₀ 1 (y, x)
  have hrow : N.typeABoxDifferential (P.boxModule hB) e =
      fun x y => P.boxCoeff N p₀ (y, x) :=
    P.typeABoxDifferential_boxModule_single N hdB h p₀
  have h₀ := congrFun (congrFun (hsq e) q₀.2) q₀.1
  rw [hrow, P.typeABoxDifferential_boxModule_apply N hB h,
    continuationMap_apply (R := R) (M := B) (P.boxCoeff N)] at h₀
  -- Its square at `1 ⊗ p₀` is the entry of `dB δ + δ * δ`.
  have hentry : ((P.boxCoeff N).map dB + P.boxCoeff N * P.boxCoeff N) p₀ q₀ =
      dB (P.boxCoeff N p₀ (q₀.1, q₀.2)) +
        ∑ p, op (P.boxCoeff N p (q₀.1, q₀.2)) • P.boxCoeff N p₀ (p.1, p.2) := by
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, op_smul_eq_mul, Prod.mk.eta]
  rw [hentry, Matrix.zero_apply]
  exact h₀

/-- **The box tensor product `P ⊠ N`** of a type `DA` bimodule `^B P_A` with a type `D`
structure over `A`, a type `D` structure over `B` on the generators `y ⊗ x`, written `(y, x)`, with
the idempotent of `y` and the coefficients `TauCeti.TypeDAStructure.boxCoeff`. It is defined when
`N` is bounded or the operations of `P` vanish from some arity on, over a ring of characteristic
two. -/
noncomputable def boxTypeD (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) : TypeDStructure dB ιB (Y × X) where
  idem p := P.idem p.1
  coeff := P.boxCoeff N
  idem_mul_coeff := P.idem_mul_boxCoeff N
  coeff_mul_idem := P.boxCoeff_mul_idem N
  map_coeff_add_coeff_mul_coeff := P.map_boxCoeff_add_boxCoeff_mul_boxCoeff N hdB h

@[simp]
theorem boxTypeD_idem (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (p : Y × X) :
    (P.boxTypeD N hdB h).idem p = P.idem p.1 :=
  (rfl)

@[simp]
theorem boxTypeD_coeff (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeD N hdB h).coeff = P.boxCoeff N :=
  (rfl)

/-- **The box of a family compatible with the idempotents is a morphism.** If the coefficients of
`φ` from `y` lie in the summand of the idempotent of `y` in `P` on the left, and those to `y'` in
the summand of the idempotent of `y'` in `P'` on the right, then `boxMatrix φ N` is a morphism
from `P ⊠ N` to `P' ⊠ N`. -/
theorem boxMatrix_mem_morphisms {Y' : Type*} [Fintype Y'] (P' : TypeDAStructure dA dB ιB Y')
    (φ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) (Matrix Y Y' B))
    (h₁ : ∀ k a y y', ιB (P.idem y) * φ k a y y' = φ k a y y')
    (h₂ : ∀ k a y y', φ k a y y' * ιB (P'.idem y') = φ k a y y') (hdB : IsUngradedDGAlgebra dB)
    (hP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    boxMatrix φ N ∈ TypeDStructure.morphisms (P.boxTypeD N hdB hP) (P'.boxTypeD N hdB hP') :=
  TypeDStructure.mem_morphisms_iff.mpr fun p q => by
    simpa only [boxTypeD_idem] using
      (⟨idem_mul_boxMatrix φ N h₁ p q, boxMatrix_mul_idem φ N h₂ p q⟩ : _ ∧ _)

/-- **Boundedness of `P ⊠ N`.** If the coefficients of `N` strictly increase a height on its
generators and those of `δ¹₁` of `P` strictly increase a height on its generators, then the type
`D` structure `P ⊠ N` is bounded, so that it can itself be paired with type `A` modules and type
`DA` bimodules whose operations do not vanish from any arity on. -/
theorem isBounded_boxTypeD_of_lt [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (h : X → ℕ)
    (hh : ∀ x x', N.coeff x x' ≠ 0 → h x < h x') : (P.boxTypeD N hdB hN).IsBounded :=
  TypeDStructure.isBounded_of_lt _ (fun p => (univ.sup g + 1) * h p.2 + g p.1)
    fun _ _ hpq => P.lt_of_boxCoeff_ne_zero N g hg h hh hpq

/-- **Associativity of the box tensor product**, `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`: the box tensor
differential of the type `A` module `M ⊠ P` with `N` is the box tensor differential of the
differential module `M` with the type `D` structure `P ⊠ N`, under the identification of the row
vectors `X → Y → M` with the row vectors `Y × X → M`. -/
theorem typeABoxDifferential_boxModule (hM : IsUngradedDGRightModule dB dM)
    (hdB : IsUngradedDGAlgebra dB) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (φ : X → Y → M) (z : X) (y' : Y) :
    N.typeABoxDifferential (P.boxModule hM) φ z y' =
      (P.boxTypeD N hdB h).boxDifferential dM (fun p => φ p.2 p.1) (y', z) := by
  rw [P.typeABoxDifferential_boxModule_apply N hM h, TypeDStructure.boxDifferential_apply,
    Pi.add_apply, boxTypeD_coeff]

end Associativity

/-! ### The box tensor product over the idempotents -/

section BoxTensor

variable {T : Type*} (P : TypeDAStructure dA dB ιB Y) (ιA : T → A)

/-- A type `DA` bimodule `^B P_A` is **compatible with right idempotents** `idemA` when each
generator `y` lies, on the right, in the summand of the idempotent `ιA (idemA y)` of `A`, and the
operations are right linear over the idempotents:
`δ¹_{k+1}(y, a₁, …, aₖ ι) = δ¹_{k+1}(y, a₁, …, aₖ) ι` for an idempotent `ι` of `A`, and
`δ¹₁(y ι) = δ¹₁(y) ι`. In terms of the coefficient matrices, for orthogonal idempotents: the
coefficient of `δ¹₁` from `y` to `y'` vanishes unless `y` and `y'` have the same idempotent, and
the coefficient of `δ¹_{k+1}` to `y'` only sees the last input through its summand
`aₖ * ιA (idemA y')`: its family of coefficient matrices is compatible with right idempotents
from `idemA` to itself (`TauCeti.IsRightIdemCompatibleFamily`). -/
abbrev IsRightIdemCompatible (idemA : Y → T) : Prop :=
  IsRightIdemCompatibleFamily P.coeff ιA idemA idemA

variable {P ιA} in
/-- **Restricting preserves the compatibility with right idempotents.** If `P` is compatible with
right idempotents `idemA`, so is its restriction `TauCeti.TypeDAStructure.restrict` to generators
closed under the operations, with the right idempotents of the generators in `P`. -/
theorem IsRightIdemCompatible.restrict {idemA : Y → T} (hP : P.IsRightIdemCompatible ιA idemA)
    (p : Y → Prop) [DecidablePred p] (hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0) :
    (P.restrict p hp).IsRightIdemCompatible ιA fun y => idemA y.val where
  coeff_zero_eq_zero a _ _ h := by
    rw [restrict_coeff]
    exact hP.coeff_zero_eq_zero a h
  coeff_update_last_mul n a y y' := by
    rw [restrict_coeff, restrict_coeff]
    exact hP.coeff_update_last_mul n a y y'

/-- A type `DA` bimodule `^B P_A` whose generator `y` lies on the right in the summand of the
idempotent `ιA (idemA y)` of `A` is **strictly unital** when its operations with an idempotent
input are those of a unit: `δ¹₂(y, ιA s) = ιB (idem y) ⊗ y` if `s = idemA y` and `0` otherwise,
the right action of `ιA s` on `y`, and `δ¹_{n+1}(y, a₁, …, aₙ) = 0` for `n ≥ 2` as soon as some
`aᵢ` is an idempotent `ιA s`. For orthogonal idempotents summing to `1` and a bimodule compatible
with the right idempotents `idemA` (`TauCeti.TypeDAStructure.IsRightIdemCompatible`), the first
condition is `δ¹₂(y, 1) = 1 ⊗ y`. -/
structure IsStrictlyUnital [DecidableEq Y] [DecidableEq T] (idemA : Y → T) : Prop where
  /-- `δ¹₂(y, ιA s)` is `ιB (idem y) ⊗ y` when `s` is the right idempotent of `y`, and `0`
  otherwise. -/
  coeff_one_apply (s : T) (y y' : Y) :
    P.coeff 1 (fun _ => ιA s) y y' = if y = y' ∧ idemA y = s then ιB (P.idem y) else 0
  /-- The operations `δ¹_{n+1}` with `n ≥ 2` vanish on tuples containing an idempotent. -/
  coeff_eq_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → A) (i : Fin n) (s : T) (hi : a i = ιA s) :
    P.coeff n a = 0

/-- A type `DA` bimodule `^B P_A` whose generator `y` lies on the right in the summand of the
idempotent `ιA (idemA y)` of `A` is **balanced over the idempotents** when, at the first input
and between consecutive inputs, its operations satisfy the relations of maps out of the tensor
products `P ⊗_I A ⊗_I ⋯ ⊗_I A` over the idempotents. At the first input,
`δ¹_{n+1}(y, a₁, …, aₙ) = δ¹_{n+1}(y, ιA (idemA y) a₁, …, aₙ)`, since `y = y ιA (idemA y)`, and
an idempotent passes from one input to the next:
`δ¹_{n+1}(y, …, aᵢ ιA s, aᵢ₊₁, …) = δ¹_{n+1}(y, …, aᵢ, ιA s aᵢ₊₁, …)`.
Compatibility with right idempotents (`TauCeti.TypeDAStructure.IsRightIdemCompatible`) is the
corresponding condition at the last input. Together they make the identity bimodule a right unit
for the box tensor product over the idempotents
(`TauCeti.TypeDAStructure.boxTensorTypeDA_identity_right_coeff`). -/
structure IsIdemBalanced (idemA : Y → T) : Prop where
  /-- The coefficient from `y` only sees the summand `ιA (idemA y) * a₀` of the first input. -/
  coeff_update_zero_idem_mul (n : ℕ) (a : Fin (n + 1) → A) (y y' : Y) :
    P.coeff (n + 1) (Function.update a 0 (ιA (idemA y) * a 0)) y y' = P.coeff (n + 1) a y y'
  /-- An idempotent passes from the right of one input to the left of the next. -/
  coeff_update_mul_idem (n : ℕ) (a : Fin (n + 1) → A) (i : Fin n) (s : T) :
    P.coeff (n + 1) (Function.update a i.castSucc (a i.castSucc * ιA s)) =
      P.coeff (n + 1) (Function.update a i.succ (ιA s * a i.succ))

variable {ιA} {X : Type*} [Fintype X] [DecidableEq X] (N : TypeDStructure dA ιA X) {idemA : Y → T}

/-- For a balanced bimodule compatible with the right idempotents, over orthogonal idempotents,
the coefficient on the inputs `ιA uᵢ * aᵢ * ιA vᵢ` vanishes unless `u₁ = idemA y`,
`vₙ = idemA y'` and `vᵢ = uᵢ₊₁` in between. -/
private theorem coeff_idem_mul_mul_idem_eq_zero (hb : P.IsIdemBalanced ιA idemA)
    (hP : P.IsRightIdemCompatible ιA idemA) (hιι : ∀ s, ιA s * ιA s = ιA s)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) {m : ℕ} (a : Fin (m + 1) → A)
    (r : Fin (m + 1) → T × T) {y y' : Y} (hr : ¬((r 0).1 = idemA y ∧
      (r (Fin.last m)).2 = idemA y' ∧ ∀ t : Fin m, (r t.castSucc).2 = (r t.succ).1)) :
    P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) y y' = 0 := by
  by_cases h₀ : (r 0).1 = idemA y
  · by_cases h₁ : (r (Fin.last m)).2 = idemA y'
    · -- An inner step changes the idempotent: pass `ιA (r t).2` on to the next input.
      obtain ⟨t, ht⟩ : ∃ t : Fin m, (r t.castSucc).2 ≠ (r t.succ).1 := by
        by_contra! h
        exact hr ⟨h₀, h₁, h⟩
      have he : Function.update (fun t => ιA (r t).1 * a t * ιA (r t).2) t.castSucc
          (ιA (r t.castSucc).1 * a t.castSucc * ιA (r t.castSucc).2 * ιA (r t.castSucc).2) =
          fun t => ιA (r t).1 * a t * ιA (r t).2 := by
        rw [mul_assoc _ (ιA _), hιι]
        exact Function.update_eq_self _ _
      rw [← he, hb.coeff_update_mul_idem, MultilinearMap.map_coord_zero _ t.succ (by
        simp only [Function.update_self, ← mul_assoc, hιo _ _ ht, zero_mul]), Matrix.zero_apply]
    · -- The last input meets the right idempotent of `y'`.
      rw [← hP.coeff_update_last_mul, MultilinearMap.map_coord_zero _ (Fin.last m) (by
        simp only [Function.update_self, mul_assoc, hιo _ _ h₁, mul_zero]), Matrix.zero_apply]
  · -- The first input meets the right idempotent of `y`.
    rw [← hb.coeff_update_zero_idem_mul, MultilinearMap.map_coord_zero _ 0 (by
      simp only [Function.update_self, ← mul_assoc, hιo _ _ (Ne.symm h₀), zero_mul]),
      Matrix.zero_apply]

/-- In length zero, the sum over the constant paths of idempotents from `idemA y` to `idemA y'`
is the coefficient of `δ¹₁` when the right idempotents of `y` and `y'` agree, and both vanish
otherwise. -/
private theorem sum_coeff_zero_idem_mul_mul_idem [Fintype T] [DecidableEq T]
    (hP : P.IsRightIdemCompatible ιA idemA) (a : Fin 0 → A) (y y' : Y) :
    ∑ w : Fin 1 → T, (if w 0 = idemA y ∧ w (Fin.last 0) = idemA y' then
      P.coeff 0 (fun t => ιA (w t.castSucc) * a t * ιA (w t.succ)) y y' else 0) =
      P.coeff 0 a y y' := by
  have hw (w : Fin 1 → T) : (fun t : Fin 0 => ιA (w t.castSucc) * a t * ιA (w t.succ)) = a :=
    Subsingleton.elim _ _
  simp only [hw, Fin.last_zero]
  by_cases h : idemA y = idemA y'
  · rw [Fintype.sum_eq_single (fun _ => idemA y) fun w hw' => ite_eq_right fun hw'' =>
      hw' (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hw''.1), ite_eq_left ⟨rfl, h⟩]
  · rw [hP.coeff_zero_eq_zero a h]
    exact Finset.sum_eq_zero fun w _ =>
      ite_eq_right fun hw' => (h (hw'.1.symm.trans hw'.2)).elim

variable {P} in
/-- **A balanced bimodule reads its inputs between the idempotents of a path.** For a type `DA`
bimodule balanced over and compatible with the right idempotents `idemA`, over orthogonal
idempotents `ιA s` of `A` summing to `1`, the coefficient of `δ¹_{n+1}(y, a₁, …, aₙ)` from `y` to
`y'` is the sum, over the paths `idemA y = w₀, w₁, …, wₙ = idemA y'` of idempotents, of the
coefficients on the inputs `ιA wᵢ₋₁ * aᵢ * ιA wᵢ`. In length zero the only path is constant, and
`δ¹₁` vanishes between generators with different right idempotents. -/
theorem IsIdemBalanced.sum_coeff_idem_mul_mul_idem [Fintype T] [DecidableEq T]
    (hb : P.IsIdemBalanced ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιι : ∀ s, ιA s * ιA s = ιA s) (hsum : ∑ s, ιA s = 1)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (n : ℕ) (a : Fin n → A) (y y' : Y) :
    ∑ w : Fin (n + 1) → T, (if w 0 = idemA y ∧ w (Fin.last n) = idemA y' then
      P.coeff n (fun t => ιA (w t.castSucc) * a t * ιA (w t.succ)) y y' else 0) =
      P.coeff n a y y' := by
  cases n with
  | zero => exact P.sum_coeff_zero_idem_mul_mul_idem hP a y y'
  | succ m =>
    -- Expand every input along `1 = ∑ s, ιA s`, on the left and on the right.
    have hexp : P.coeff (m + 1) a y y' = ∑ r : Fin (m + 1) → T × T,
        P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) y y' := by
      have hco : CompleteOrthogonalIdempotents ιA := ⟨⟨hιι, fun s t h => hιo s t h⟩, hsum⟩
      have ha : a = fun t => ∑ u : T × T, ιA u.1 * a t * ιA u.2 := funext fun t => by
        rw [Fintype.sum_prod_type, hco.sum_sum_mul_mul]
      have hsum' : P.coeff (m + 1) a = ∑ r : Fin (m + 1) → T × T,
          P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) := by
        conv_lhs => rw [ha]
        exact MultilinearMap.map_sum _ _
      rw [hsum', Matrix.sum_apply]
    -- Only the expansions along a path of idempotents from `idemA y` to `idemA y'` survive.
    have hzero (r : Fin (m + 1) → T × T) (hr : ¬((r 0).1 = idemA y ∧
        (r (Fin.last m)).2 = idemA y' ∧ ∀ t : Fin m, (r t.castSucc).2 = (r t.succ).1)) :
        P.coeff (m + 1) (fun t => ιA (r t).1 * a t * ιA (r t).2) y y' = 0 :=
      P.coeff_idem_mul_mul_idem_eq_zero hb hP hιι hιo a r hr
    rw [hexp, ← Finset.sum_filter, ← Finset.sum_filter_of_ne fun r _ hr =>
      not_not.mp fun h => hr (hzero r h)]
    refine Finset.sum_nbij' (fun w t => (w t.castSucc, w t.succ))
      (fun r => Fin.cons (idemA y) fun t => (r t).2) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, by rw [Fin.succ_last, hw.2], fun t => by rw [Fin.succ_castSucc]⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ, hr.2.1]⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      funext t
      cases t using Fin.cases with
      | zero => exact hw.1.symm
      | succ t => rfl
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      funext t
      refine Prod.ext ?_ (by simp only [Fin.cons_succ])
      cases t using Fin.cases with
      | zero => exact hr.1.symm
      | succ t => rw [← Fin.succ_castSucc, Fin.cons_succ, hr.2.2 t]

/-- **The generators of `P ⊠ N` over the idempotents are closed under `δ¹`.** If `P` is compatible
with right idempotents `idemA` and the idempotents of `A` are orthogonal, the coefficient of
`P ⊠ N` from a generator `(y, x)` with `idemA y = idem x` to a generator `(y', x')` with
`idemA y' ≠ idem x'` vanishes: these elementary tensors `y' ⊗ x'` are zero over the idempotents,
and `δ¹` of `y ⊗ x` does not reach them. -/
theorem boxCoeff_eq_zero_of_isRightIdemCompatible (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) {p q : Y × X} (hp : idemA p.1 = N.idem p.2)
    (hq : idemA q.1 ≠ N.idem q.2) : P.boxCoeff N p q = 0 := by
  rw [boxCoeff_eq_boxMatrix]
  exact boxMatrix_eq_zero_of_isRightIdemCompatibleFamily P.coeff N hP hιA hp hq

variable [DecidableEq T] [CharP R 2]

/-- **The box tensor product over the idempotents** `P ⊠_I N` of a type `DA` bimodule compatible
with right idempotents `idemA` and a type `D` structure `N` over `A` with orthogonal idempotents:
the type `D` structure over `B` on the generators `y ⊗ x` with matching idempotents
`idemA y = idem x`, with the coefficients of `P ⊠ N`
(`TauCeti.TypeDAStructure.boxTypeD`). The other elementary tensors vanish in the tensor product
over the idempotents, and `δ¹` of `P ⊠ N` does not reach them from the matching ones
(`TauCeti.TypeDAStructure.boxCoeff_eq_zero_of_isRightIdemCompatible`). It is defined when `N` is
bounded or the operations of `P` vanish from some arity on, over a ring of characteristic two. -/
noncomputable def boxTensorTypeD (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    TypeDStructure dB ιB {p : Y × X // idemA p.1 = N.idem p.2} :=
  (P.boxTypeD N hdB h).restrict (fun p => idemA p.1 = N.idem p.2)
    fun _ _ hp hq => by
      rw [boxTypeD_coeff]
      exact P.boxCoeff_eq_zero_of_isRightIdemCompatible N hP hιA hp hq

variable {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0}

@[simp]
theorem boxTensorTypeD_idem (p : {p : Y × X // idemA p.1 = N.idem p.2}) :
    (P.boxTensorTypeD N hP hιA hdB h).idem p = P.idem p.val.1 := by
  rw [boxTensorTypeD, TypeDStructure.restrict_idem, boxTypeD_idem]

@[simp]
theorem boxTensorTypeD_coeff (p q : {p : Y × X // idemA p.1 = N.idem p.2}) :
    (P.boxTensorTypeD N hP hιA hdB h).coeff p q = P.boxCoeff N p q := by
  rw [boxTensorTypeD, TypeDStructure.restrict_coeff, boxTypeD_coeff]

/-- `P ⊠_I N` is the restriction of `P ⊠ N` to the generators `(y, x)` with matching idempotents
`idemA y = idem x`. -/
theorem boxTensorTypeD_eq_restrict :
    P.boxTensorTypeD N hP hιA hdB h =
      (P.boxTypeD N hdB h).restrict (fun p => idemA p.1 = N.idem p.2) fun _ _ hp hq => by
        rw [boxTypeD_coeff]
        exact P.boxCoeff_eq_zero_of_isRightIdemCompatible N hP hιA hp hq :=
  (rfl)

/-- **Boundedness of `P ⊠_I N`.** If the coefficients of `N` strictly increase a height on its
generators and those of `δ¹₁` of `P` strictly increase a height on its generators, then the box
tensor product over the idempotents is bounded, as `P ⊠ N` is
(`TauCeti.TypeDAStructure.isBounded_boxTypeD_of_lt`). -/
theorem isBounded_boxTensorTypeD_of_lt [DecidableEq Y]
    (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (h : X → ℕ)
    (hh : ∀ x x', N.coeff x x' ≠ 0 → h x < h x') :
    (P.boxTensorTypeD N hP hιA hdB hN).IsBounded :=
  TypeDStructure.isBounded_of_lt _ (fun p => (univ.sup g + 1) * h p.val.2 + g p.val.1)
    fun p q hpq => by
      rw [boxTensorTypeD_coeff] at hpq
      exact P.lt_of_boxCoeff_ne_zero N g hg h hh hpq

end BoxTensor

/-! ### The identity bimodule -/

section Identity

variable {d : A →ₗ[R] A} {ι : S → A}

variable (ι) in
/-- The operations of the identity bimodule: `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t`, all others
zero. -/
private noncomputable def identityCoeff :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix S S A)
  | 0 => 0
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) A (Matrix S S A) 0 (blockLinear ι)
  | _ + 2 => 0

private theorem identityCoeff_one_apply (a : Fin 1 → A) (s t : S) :
    identityCoeff (R := R) ι 1 a s t = ι s * a 0 * ι t :=
  blockLinear_apply ι (a 0) s t

private theorem identityCoeff_apply_of_eq_one {n : ℕ} (hn : n = 1) (a : Fin n → A) (s t : S) :
    identityCoeff (R := R) ι n a s t = ι s * a ⟨0, by omega⟩ * ι t := by
  subst hn
  exact identityCoeff_one_apply a s t

private theorem identityCoeff_eq_zero {n : ℕ} (hn : n ≠ 1) :
    identityCoeff (R := R) ι n = 0 := by
  match n, hn with
  | 0, _ => rfl
  | _ + 2, _ => rfl

private theorem identityCoeff_apply_eq_zero {n : ℕ} (hn : n ≠ 1) (a : Fin n → A) :
    identityCoeff (R := R) ι n a = 0 := by
  rw [identityCoeff_eq_zero hn, zero_apply]

/-- The relation of length two of the identity bimodule:
`∑ u, ι s * a₀ * ι u * ι u * a₁ * ι t = ι s * a₀ * a₁ * ι t` cancels the product term. -/
private theorem identityCoeff_stasheff_two [Fintype S] [CharP R 2] (hιι : ∀ s, ι s * ι s = ι s)
    (hsum : ∑ s, ι s = 1) (a : Fin 2 → A) :
    typeDAComp (identityCoeff (R := R) ι) 2 a + (identityCoeff (R := R) ι 2 a).map d +
      ungradedStasheffDiff (identityCoeff (R := R) ι) d 2 a +
        ungradedStasheffMul (identityCoeff (R := R) ι) 2 a = 0 := by
  -- `∑ u, ι s * a₀ * ι u * ι u * a₁ * ι t = ι s * a₀ * a₁ * ι t`, the product term.
  have hmid : (identityCoeff (R := R) ι ((1 : Fin 3) : ℕ) fun l => a ⟨l, by omega⟩) *
      (identityCoeff (R := R) ι (2 - ((1 : Fin 3) : ℕ)) fun l =>
        a ⟨((1 : Fin 3) : ℕ) + l, by omega⟩) =
      identityCoeff (R := R) ι 1 fun _ => a 0 * a 1 :=
    blockLinear_mul_blockLinear (R := R) hιι hsum (a 0) (a 1)
  have hmul : Fin.contractNth (0 : Fin 1).castSucc (· * ·) a = fun _ => a 0 * a 1 :=
    funext fun l => by
      rw [Fin.fin_one_eq_zero l, Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.castSucc_zero,
        Fin.succ_zero_eq_one]
  -- Only the composite `δ₁ * δ₁` and the product term survive, and they cancel.
  rw [typeDAComp_def, Fin.sum_univ_three, hmid, ungradedStasheffDiff_def,
    ungradedStasheffMul_succ, Fin.sum_univ_one, hmul]
  simp only [ne_eq, identityCoeff_apply_eq_zero, Fin.val_zero, Fin.val_two, Nat.sub_zero,
    Nat.sub_self, zero_ne_one, OfNat.ofNat_ne_one, not_false_eq_true, Matrix.mul_zero,
    Matrix.map_zero _ (map_zero d), Finset.sum_const_zero, zero_add, add_zero]
  exact add_self_eq_zero_of_charTwo R _

variable [Fintype S] [CharP R 2]

variable (ι) in
/-- **The identity type `DA` bimodule** `[I]` of a differential algebra `(A, d)` whose idempotents
`ι s` are cycles and sum to `1`, over a ring of characteristic two: one generator `s` at each
idempotent, with `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` and all other operations zero. -/
noncomputable def identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) : TypeDAStructure d d ι S where
  idem s := s
  coeff := identityCoeff ι
  idem_mul_coeff n a s t := by
    rcases eq_or_ne n 1 with rfl | hn
    · rw [identityCoeff_one_apply, ← mul_assoc, ← mul_assoc, hιι]
    · rw [identityCoeff_apply_eq_zero hn, Matrix.zero_apply, mul_zero]
  coeff_mul_idem n a s t := by
    rcases eq_or_ne n 1 with rfl | hn
    · rw [identityCoeff_one_apply, mul_assoc, hιι]
    · rw [identityCoeff_apply_eq_zero hn, Matrix.zero_apply, zero_mul]
  stasheff n a := by
    -- The relation of length one is the Leibniz rule for `ι s * a * ι t`, and that of length two
    -- is `∑ u, ι s * a * ι u * ι u * b * ι t = ι s * a * b * ι t`.
    -- The only nonzero operation has one algebra input, so composites vanish except in length two.
    have hcomp (n : ℕ) (hn : n ≠ 2) (a : Fin n → A) :
        typeDAComp (identityCoeff (R := R) ι) n a = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rcases eq_or_ne (k : ℕ) 1 with hk | hk
        · rw [identityCoeff_apply_eq_zero (n := n - k) (by omega), Matrix.mul_zero]
        · rw [identityCoeff_apply_eq_zero hk, Matrix.zero_mul]
    match n with
    | 0 =>
      simp [hcomp 0 (by decide), ungradedStasheffDiff_def,
        identityCoeff_apply_eq_zero (n := 0) (by decide)]
    | 1 =>
      have hmap : (identityCoeff (R := R) ι 1 a).map d =
          identityCoeff (R := R) ι 1 fun _ => d (a 0) := by
        ext s t
        simp only [Matrix.map_apply, identityCoeff_one_apply, hd.map_mul, hι, mul_zero, zero_mul,
          add_zero, zero_add]
      have hupd : Function.update a 0 (d (a 0)) = fun _ => d (a 0) :=
        funext fun l => by rw [Fin.fin_one_eq_zero l, Function.update_self]
      simp only [hcomp 1 (by decide), hmap, ungradedStasheffDiff_def, Fin.sum_univ_one, hupd,
        ungradedStasheffMul_succ, identityCoeff_apply_eq_zero (n := 0) (by decide),
        Finset.sum_const_zero, zero_add, add_zero]
      exact add_self_eq_zero_of_charTwo R _
    | 2 => exact identityCoeff_stasheff_two hιι hsum a
    | n + 3 =>
      simp [hcomp (n + 3) (by omega), ungradedStasheffDiff_def, ungradedStasheffMul_succ,
        identityCoeff_apply_eq_zero]

@[simp]
theorem identity_idem (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (s : S) :
    (identity ι hd hι hιι hsum).idem s = s :=
  (rfl)

/-- The operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` of the identity bimodule. -/
@[simp]
theorem identity_coeff_one_apply (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (a : Fin 1 → A) (s t : S) :
    (identity ι hd hι hιι hsum).coeff 1 a s t = ι s * a 0 * ι t :=
  identityCoeff_one_apply a s t

/-- The operations of the identity bimodule other than `δ¹₂` vanish. -/
theorem identity_coeff_eq_zero (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (hn : n ≠ 1) :
    (identity ι hd hι hιι hsum).coeff n = 0 :=
  identityCoeff_eq_zero hn

/-- The operations of the identity bimodule vanish from arity two on, so it can be boxed with any
type `D` structure (`TauCeti.TypeDAStructure.boxTypeD`). -/
theorem exists_forall_ge_identity_coeff_eq_zero (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    ∃ K, ∀ k, K ≤ k → (identity ι hd hι hιι hsum).coeff k = 0 :=
  ⟨2, fun _ hk => identity_coeff_eq_zero hd hι hιι hsum (by omega)⟩

/-- **The coefficients of `[I] ⊠ N`.** If moreover the idempotents are orthogonal, the coefficient
of `[I] ⊠ N` from `(s, x)` to `(t, x')` is the coefficient of `N` from `x` to `x'` when `s` and `t`
are the idempotents of `x` and `x'`, and zero otherwise. So the coefficients restricted to the
generators `(idem x, x)` are those of `N`, and the other generators, the elementary tensors
`s ⊗ x` with `ι s * ι (idem x) = 0` that vanish over the idempotents, carry zero coefficients. -/
theorem boxCoeff_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0)
    [DecidableEq S] {X : Type*} [Fintype X] [DecidableEq X] (N : TypeDStructure d ι X)
    (p q : S × X) :
    (identity ι hd hι hιι hsum).boxCoeff N p q =
      if p.1 = N.idem p.2 ∧ q.1 = N.idem q.2 then N.coeff p.2 q.2 else 0 := by
  have hzero {k : ℕ} (hk : k ≠ 1) (t : PiTensorProduct R fun _ : Fin k => A) :
      PiTensorProduct.lift ((identity ι hd hι hιι hsum).coeff k) t = 0 := by
    rw [identity_coeff_eq_zero hd hι hιι hsum hk, map_zero, LinearMap.zero_apply]
  simp only [boxCoeff_eq_sum _ N (K := 2) fun k hk x x' => hzero (by omega) _,
    Finset.sum_range_succ, Finset.sum_range_zero, hzero zero_ne_one, Matrix.zero_apply, zero_add,
    N.iteratedCoeff_one, PiTensorProduct.lift.tprod, identity_coeff_one_apply]
  -- `ι s * δ * ι t` with `δ = ι (idem x) * δ * ι (idem x')`.
  by_cases h₁ : p.1 = N.idem p.2
  · by_cases h₂ : q.1 = N.idem q.2
    · rw [ite_eq_left ⟨h₁, h₂⟩, h₁, h₂, N.idem_mul_coeff, N.coeff_mul_idem]
    · -- `δ = δ * ι (idem x')` and `ι (idem x') * ι t = 0`.
      rw [ite_eq_right fun h => h₂ h.2, ← N.coeff_mul_idem]
      simp only [mul_assoc, hιo _ _ (Ne.symm h₂), mul_zero]
  · -- `δ = ι (idem x) * δ` and `ι s * ι (idem x) = 0`.
    rw [ite_eq_right fun h => h₁ h.1, ← N.idem_mul_coeff]
    simp only [← mul_assoc, hιo _ _ h₁, zero_mul]

/-- The identity bimodule is compatible with right idempotents, the generator `s` lying on the
right in the summand of `ι s`: its only operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` sees `a`
through `a * ι t` in its coefficient to `t`. -/
theorem isRightIdemCompatible_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    (identity ι hd hι hιι hsum).IsRightIdemCompatible ι id where
  coeff_zero_eq_zero a s t _ := by
    rw [identity_coeff_eq_zero hd hι hιι hsum zero_ne_one, zero_apply, Matrix.zero_apply]
  coeff_update_last_mul n a s t := by
    match n with
    | 0 => simp [identity_coeff_one_apply, mul_assoc, hιι]
    | n + 1 =>
      simp [identity_coeff_eq_zero hd hι hιι hsum (show n + 1 + 1 ≠ 1 by omega)]

/-- The identity bimodule is balanced over the idempotents, the generator `s` lying on the right
in the summand of `ι s`: its only operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` sees `a` through
`ι s * a`, and it has no operations with two or more inputs between which an idempotent could
pass. -/
theorem isIdemBalanced_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    (identity ι hd hι hιι hsum).IsIdemBalanced ι id where
  coeff_update_zero_idem_mul n a s t := by
    match n with
    | 0 => simp [identity_coeff_one_apply, ← mul_assoc, hιι]
    | n + 1 =>
      simp [identity_coeff_eq_zero hd hι hιι hsum (show n + 1 + 1 ≠ 1 by omega)]
  coeff_update_mul_idem n _ i _ := by
    rw [identity_coeff_eq_zero hd hι hιι hsum (show n + 1 ≠ 1 by have := i.pos; omega),
      zero_apply, zero_apply]

variable [DecidableEq S] {X : Type*} [Fintype X] [DecidableEq X]

/-- **The identity bimodule is strictly unital** for orthogonal idempotents: its operation
`δ¹₂(s, ι u) = ∑ t, ι s * ι u * ι t ⊗ t` is `ι s ⊗ s` when `u = s` and `0` otherwise, and it has no
operations with more inputs. -/
theorem isStrictlyUnital_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) :
    (identity ι hd hι hιι hsum).IsStrictlyUnital ι id where
  coeff_one_apply u s t := by
    rw [identity_coeff_one_apply, identity_idem, id]
    by_cases hsu : s = u
    · subst hsu
      by_cases hst : s = t
      · subst hst
        rw [hιι, hιι, ite_eq_left ⟨rfl, rfl⟩]
      · rw [hιι, hιo _ _ hst, ite_eq_right fun h => hst h.1]
    · rw [hιo _ _ hsu, zero_mul, ite_eq_right fun h => hsu h.2]
  coeff_eq_zero {n} hn a _ _ _ := by
    rw [identity_coeff_eq_zero hd hι hιι hsum (show n ≠ 1 by omega), zero_apply]

/-- **`[I] ⊠ N` is `N` over the idempotents.** If the idempotents are moreover orthogonal, the
generators of the box tensor product over the idempotents of the identity bimodule with `N` are
the pairs `(idem x, x)`, identified with the generators `x` of `N` by `p ↦ p.1.2`, and this
identification carries the coefficients of `[I] ⊠_I N` to those of `N`. It also carries the
idempotents (`TauCeti.TypeDAStructure.boxTensorTypeD_identity_idem`), so it is an isomorphism of
type `D` structures. -/
theorem boxTensorTypeD_identity_coeff (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0)
    (N : TypeDStructure d ι X) (p q : {p : S × X // p.1 = N.idem p.2}) :
    ((identity ι hd hι hιι hsum).boxTensorTypeD N (isRightIdemCompatible_identity hd hι hιι hsum)
        hιo hd (Or.inr (exists_forall_ge_identity_coeff_eq_zero hd hι hιι hsum))).coeff
        p q =
      N.coeff p.val.2 q.val.2 := by
  rw [boxTensorTypeD_coeff, boxCoeff_identity hd hι hιι hsum hιo,
    ite_eq_left ⟨p.property, q.property⟩]

/-- The idempotent of a generator `(idem x, x)` of `[I] ⊠_I N` is the idempotent of `x`. -/
theorem boxTensorTypeD_identity_idem (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0)
    (N : TypeDStructure d ι X) (p : {p : S × X // p.1 = N.idem p.2}) :
    ((identity ι hd hι hιι hsum).boxTensorTypeD N (isRightIdemCompatible_identity hd hι hιι hsum)
        hιo hd (Or.inr (exists_forall_ge_identity_coeff_eq_zero hd hι hιι hsum))).idem
        p =
      N.idem p.val.2 := by
  rw [boxTensorTypeD_idem, identity_idem, p.property]

end Identity

end TypeDAStructure

end TauCeti
