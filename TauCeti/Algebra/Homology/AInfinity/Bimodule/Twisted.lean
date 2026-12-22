/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Opposite
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Twisting the right action of an ungraded `A∞` bimodule

Let `_B M_A` be an ungraded `A∞` bimodule (`TauCeti.UngradedAInfinityBimodule`), with operations
`m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`, and let `β ∈ A` be a Maurer–Cartan element,
`d β + β * β = 0`. Feeding `β` into every right input and summing over the number of right inputs
gives operations with left inputs only,

`m^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ m_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`

(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct`), and these satisfy the `A∞` relations of a
left module over `B`. Summed over the number of right inputs, the relations of `M` with right
inputs `β, …, β` keep their composite terms and their differential and product terms in the left
inputs; their terms in the right inputs combine into insertions of the curvature
`d β + β * β = 0`. The sum is infinite in general, and the construction needs a boundedness
hypothesis: the operations vanish from some number of right inputs on, for each number of left
inputs, on the tuples of elements of a set containing `β` and `d β`. For an element `β` that is
not a Maurer–Cartan element, the same computation expresses the relations of the twisted operations
through the insertions of its curvature
(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff_add_sum_eq_zero`).

A left `A∞` module over `B` is a right `A∞` module over the opposite algebra `Bᵐᵒᵖ`, with the order
of the algebra inputs reversed and the differential `op ∘ d ∘ unop`
(`TauCeti.UngradedAInfinityRightModule.ofLeft`). In this form the twisted operations are an
ungraded `A∞` right module over `Bᵐᵒᵖ` (`TauCeti.UngradedAInfinityBimodule.twistedLeftModule`).
This is the form in which a type `AA` bimodule is paired with a type `D` structure in bordered
Floer homology: a type `AA` bimodule over `(A(Z₁), A(Z₂))` is right over both algebras, that is
left over `A(Z₁)ᵐᵒᵖ`, and its box tensor product with a type `D` structure over `A(Z₂)` is a type
`A` module over `A(Z₁)`.

For the box tensor product, the twisting element is the coefficient matrix of a type `D`
structure in the matrix algebra `Matrix X X A`, and the bimodule is the matrix bimodule of row
vectors `X → M` (`TauCeti.UngradedAInfinityBimodule.matrix`).

**Morphisms and homotopies.** Twisting applies in the same way to a morphism `f` of bimodules from
`M` to `M'` (`TauCeti.UngradedAInfinityBimoduleHom`):
`f^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ f_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap`). Summed over the number of right inputs,
the relations of `f` with right inputs `β, …, β` are the relations of a morphism of left modules
between the twisted bimodules (`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap_stasheff`), so
`f^β` is a morphism of the twisted modules over `Bᵐᵒᵖ`
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom`), the identity twists to the
identity, and a composite twists to the composite of the twisted morphisms
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom_comp`). A homotopy `H` between `f`
and `g` twists to a homotopy between `f^β` and `g^β`
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftModuleHomotopy`). Each needs the
boundedness hypothesis for `f`, `g` and `H` as well as for the bimodules. The composite terms,
the terms in the left inputs and the terms in the right inputs of these sums are computed once,
for arbitrary families of multilinear maps, and serve the operations, morphisms and homotopies
alike.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct`: the operations twisted by `β`.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftModule`: under the boundedness hypothesis, the
  twisted operations as an `A∞` right module over `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap`: the components of a morphism twisted by
  `β`.
* `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom`: under the boundedness hypotheses,
  the morphism of twisted modules over `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftModuleHomotopy`: the components of a
  homotopy twisted by `β`, and the homotopy of morphisms of twisted modules.

## Main results

* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum`: the twisted operations as
  finite sums.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff_add_sum_eq_zero`: for any `β`, the
  relations of the twisted operations plus the insertions of the curvature `d β + β * β` sum to
  zero.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`: the twisted operations satisfy the
  `A∞` relations of a left module.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftModule_act`: the operations of the module over
  `Bᵐᵒᵖ` are the twisted operations on the reversed, unopposed inputs.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_zero`: with no left input, the twisted
  operation is the twisted differential of the underlying right module.
* `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap_stasheff` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap_stasheff`: twisted morphisms and
  homotopies satisfy the relations of morphisms and homotopies of left modules.
* `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom_id`: the identity twists to the
  identity.
* `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap_comp` and
  `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom_comp`: twisting commutes with
  composition.
* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.twistedLeftAct_eq_zero`: for a strictly
  unital bimodule, the twisted operations with at least two left inputs vanish on a left unit.
* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_matrix_twistedLeftAct_apply`:
  twisting the matrix bimodule of a strictly unital bimodule preserves the summands of the right
  units.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (morphisms and homotopies of type `AA`
  bimodules) and §2.3 (box tensor products of type `AA` bimodules with type `D` structures, and
  their boundedness hypotheses).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M]

namespace UngradedAInfinityBimodule

variable {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} (Mm : UngradedAInfinityBimodule dB dA M)

/-! ### Twisting the right action by a Maurer–Cartan element -/

section Twisted

variable (β : A)

/-- The operations of `M` **twisted by `β`** on the right,
`m^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ m_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`, as a multilinear map in the
left inputs. It is a finite sum when `m_{i,1,n}(·, ·, β, …, β)` vanishes for large `n`
(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_eq_sum`); otherwise this `finsum` is `0` by
convention. -/
noncomputable def twistedLeftAct (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M) :=
  ∑ᶠ n, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i

theorem twistedLeftAct_def (i : ℕ) :
    Mm.twistedLeftAct β i = ∑ᶠ n, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i :=
  (rfl)

/-- A family of multilinear maps with right inputs `β, …, β`, summed over the number of right
inputs, is a finite sum when it vanishes from `K` right inputs on. -/
private theorem finsum_leftFamily_eq_sum {P Q : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q))) {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, act i n b (fun _ => β) = 0) :
    ∑ᶠ n, ungradedBimoduleLeftFamily act n (fun _ => β) i =
      ∑ n ∈ range K, ungradedBimoduleLeftFamily act n (fun _ => β) i := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Function.mem_support] at hn
  rw [coe_range, Set.mem_Iio]
  by_contra hKn
  exact hn (MultilinearMap.ext fun b => by
    rw [ungradedBimoduleLeftFamily_apply, h n (not_lt.mp hKn) b, _root_.zero_apply])

/-- When `m_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`, the twisted operation `m^β_{i+1}` is the
sum of the operations with fewer than `K` right inputs. -/
theorem twistedLeftAct_eq_sum {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) :
    Mm.twistedLeftAct β i = ∑ n ∈ range K, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i :=
  finsum_leftFamily_eq_sum β Mm.act h

/-- When `m_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`,
`m^β_{i+1}(b, m) = ∑_{n < K} m_{i,1,n}(b, m, β, …, β)`. -/
theorem twistedLeftAct_apply_eq_sum {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    Mm.twistedLeftAct β i b m = ∑ n ∈ range K, Mm.act i n b (fun _ => β) m := by
  rw [Mm.twistedLeftAct_eq_sum β h, _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply]

variable {β}

/-! The relations of the twisted operations, and of twisted morphisms and homotopies, are the
relations of the untwisted families with right inputs `β, …, β`, summed over the number of right
inputs. The following lemmas compute each kind of term of these sums for arbitrary families, given
the finite sums `T` that the twisted families reduce to. -/

section Families

variable {P Q V : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup V] [Module R V]

/-- The composite terms of a family `φ` after a family `ψ` with right inputs `β, …, β`, summed over
at most `2 K` right inputs, are the composites of their twisted families `Tφ` and `Tψ`, when the
families vanish from `K` right inputs `β` on. -/
private theorem sum_ungradedBimoduleComp_const
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (Q →ₗ[R] V)))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q)))
    (Tφ : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (Q →ₗ[R] V))
    (Tψ : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (P →ₗ[R] Q)) {i K : ℕ}
    (hφ : ∀ p ≤ i, ∀ n, K ≤ n → ∀ b : Fin p → B, φ p n b (fun _ => β) = 0)
    (hψ : ∀ p ≤ i, ∀ n, K ≤ n → ∀ b : Fin p → B, ψ p n b (fun _ => β) = 0)
    (hTφ : ∀ p ≤ i, Tφ p = ∑ n ∈ range K, ungradedBimoduleLeftFamily φ n (fun _ => β) p)
    (hTψ : ∀ p ≤ i, Tψ p = ∑ n ∈ range K, ungradedBimoduleLeftFamily ψ n (fun _ => β) p)
    (b : Fin i → B) (m : P) :
    ∑ N ∈ range (2 * K + 1), ungradedBimoduleComp φ ψ i N b (fun _ => β) m =
      ∑ p : Fin (i + 1), Tφ p (fun l => b ⟨l, by omega⟩)
        (Tψ (i - p) (fun l => b ⟨p + l, by omega⟩) m) := by
  simp only [ungradedBimoduleComp_def]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hp := p.isLt
  set f : ℕ → ℕ → V := fun q r => φ p r (fun l => b ⟨l, by omega⟩) (fun _ => β)
    (ψ (i - p) q (fun l => b ⟨p + l, by omega⟩) (fun _ => β) m) with hf
  have hN (N : ℕ) : ∑ q : Fin (N + 1), φ p (N - q) (fun l => b ⟨l, by omega⟩)
      (fun _ => β) (ψ (i - p) q (fun l => b ⟨p + l, by omega⟩) (fun _ => β) m) =
        ∑ q ∈ range (N + 1), f q (N - q) :=
    Fin.sum_univ_eq_sum_range (fun q => f q (N - q)) (N + 1)
  have hfi (q r : ℕ) (hq : K ≤ q) : f q r = 0 := by
    simp [hf, hψ (i - p) (by omega) q hq]
  have hfj (q r : ℕ) (hr : K ≤ r) : f q r = 0 := by
    simp [hf, hφ p (by omega) r hr]
  rw [sum_congr rfl fun N _ => hN N, sum_range_triangle_two_mul_add_one K f hfi hfj,
    hTψ (i - p) (by omega), hTφ p (by omega)]
  simp only [_root_.sum_apply, LinearMap.sum_apply, ungradedBimoduleLeftFamily_apply, map_sum, hf]

/-- The differential terms in the left inputs of a family with right inputs `β, …, β`, summed over
fewer than `N₀` right inputs, are those of its twisted family `T`, when `T` is that sum. -/
private theorem sum_stasheffDiff_left_const
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q)))
    (T : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (P →ₗ[R] Q)) {i N₀ : ℕ}
    (hT : T i = ∑ n ∈ range N₀, ungradedBimoduleLeftFamily act n (fun _ => β) i)
    (b : Fin i → B) (m : P) :
    ∑ N ∈ range N₀, ungradedStasheffDiff (ungradedBimoduleLeftFamily act N (fun _ => β)) dB
        i b m = ungradedStasheffDiff T dB i b m := by
  simp only [ungradedStasheffDiff_apply, hT, _root_.sum_apply, LinearMap.sum_apply]
  rw [sum_comm]

/-- The product terms in the left inputs of a family with right inputs `β, …, β`, summed over fewer
than `N₀` right inputs, are those of its twisted family `T`, when `T` is that sum. -/
private theorem sum_stasheffMul_left_const
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q)))
    (T : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (P →ₗ[R] Q)) {i N₀ : ℕ}
    (hT : ∀ p ≤ i, T p = ∑ n ∈ range N₀, ungradedBimoduleLeftFamily act n (fun _ => β) p)
    (b : Fin i → B) (m : P) :
    ∑ N ∈ range N₀, ungradedStasheffMul (ungradedBimoduleLeftFamily act N (fun _ => β)) i b m =
      ungradedStasheffMul T i b m := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [ungradedStasheffMul_succ_apply, hT i (by omega), _root_.sum_apply,
      LinearMap.sum_apply]
    rw [sum_comm]

/-- The terms in the right inputs of the relations of a family with right inputs `β, …, β`, summed
over at most `N₀` right inputs, are the insertions of the curvature `d β + β * β` into fewer than
`N₀` right inputs, when the family vanishes with `N₀` right inputs: the differential terms with `n`
right inputs and the product terms with `n + 1` right inputs combine into these insertions. -/
private theorem sum_stasheff_right_const_eq_sum
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] Q)) {N₀ : ℕ}
    (hlast : ∀ l : Fin N₀, g N₀ (Function.update (fun _ => β) l (dA β)) = 0) (m : P) :
    ∑ N ∈ range (N₀ + 1), (ungradedStasheffDiff g dA N (fun _ => β) m +
      ungradedStasheffMul g N (fun _ => β) m) =
      ∑ N ∈ range N₀, ∑ l : Fin N, g N (Function.update (fun _ => β) l (dA β + β * β)) m := by
  rw [sum_add_distrib, sum_range_succ, sum_range_succ' (fun N =>
    ungradedStasheffMul g N (fun _ => β) m), ungradedStasheffMul_zero_apply, add_zero,
    ungradedStasheffDiff_apply]
  simp only [hlast, LinearMap.zero_apply, sum_const_zero, add_zero, ungradedStasheffDiff_apply,
    ungradedStasheffMul_succ_apply, Fin.contractNth_castSucc_const, ← sum_add_distrib]
  refine sum_congr rfl fun N _ => sum_congr rfl fun l _ => ?_
  rw [← LinearMap.add_apply, ← MultilinearMap.map_update_add]

/-- The terms in the right inputs of the relations of a family with right inputs `β, …, β`, summed
over at most `N₀` right inputs, vanish when `β` is a Maurer–Cartan element and the family vanishes
with `N₀` right inputs: the curvature `d β + β * β` they insert is `0`. -/
private theorem sum_stasheff_right_const (hβ : dA β + β * β = 0)
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] Q)) {N₀ : ℕ}
    (hlast : ∀ l : Fin N₀, g N₀ (Function.update (fun _ => β) l (dA β)) = 0) (m : P) :
    ∑ N ∈ range (N₀ + 1), (ungradedStasheffDiff g dA N (fun _ => β) m +
      ungradedStasheffMul g N (fun _ => β) m) = 0 := by
  rw [sum_stasheff_right_const_eq_sum g hlast, hβ]
  simp

end Families

variable (β) in
/-- **The relations of the twisted operations plus the insertions of the curvature sum to zero.**
Let `β ∈ A` be any element, and suppose that the operations `m_{p,1,n}` with `p ≤ i` left inputs
vanish for `n ≥ K` on every tuple of elements of a set `U` containing `β`, `d β` and the curvature
`d β + β * β`. Then the left-hand side of the relation of length `i` of a left `A∞` module for the
twisted operations `m^β`, plus the sum over `n < K` and the `n` slots of
`m_{i,1,n}(b₁, …, bᵢ, m, β, …, β, d β + β * β, β, …, β)`, the curvature inserted once, is zero. When
`β` is a Maurer–Cartan element these insertions vanish
(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`). -/
theorem twistedLeftAct_stasheff_add_sum_eq_zero {U : Set A} (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hcU : dA β + β * β ∈ U) {i K : ℕ}
    (hU : ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act p n b u = 0)
    (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), Mm.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff (Mm.twistedLeftAct β) dB i b m +
      ungradedStasheffMul (Mm.twistedLeftAct β) i b m +
      ∑ n ∈ range K, ∑ l : Fin n,
        Mm.act i n b (Function.update (fun _ => β) l (dA β + β * β)) m = 0 := by
  have hupd {n : ℕ} (l : Fin n) {c : A} (hc : c ∈ U) (t : Fin n) :
      Function.update (fun _ => β) l c t ∈ U := by
    rcases eq_or_ne t l with rfl | ht
    · rwa [Function.update_self]
    · rwa [Function.update_of_ne ht]
  have hc (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K ≤ n) (b' : Fin p → B) :
      Mm.act p n b' (fun _ => β) = 0 :=
    hU p hp n hn b' _ fun _ => hβU
  have hT (N₀ : ℕ) (hN₀ : K ≤ N₀) (p : ℕ) (hp : p ≤ i) :
      Mm.twistedLeftAct β p = ∑ n ∈ range N₀, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) p :=
    Mm.twistedLeftAct_eq_sum β fun n hn => hc p hp n (hN₀.trans hn)
  -- The relations with at most `2 K` right inputs `β`, summed.
  have h := sum_eq_zero (s := range (2 * K + 1)) fun N _ => Mm.stasheff i N b (fun _ => β) m
  simp only [sum_add_distrib] at h
  rw [sum_ungradedBimoduleComp_const _ _ _ _ hc hc (hT K le_rfl) (hT K le_rfl),
    sum_stasheffDiff_left_const _ _ (hT _ (by omega) i le_rfl),
    sum_stasheffMul_left_const _ _ (hT _ (by omega)), add_assoc, ← sum_add_distrib,
    sum_stasheff_right_const_eq_sum _ (fun l => hU i le_rfl _ (by omega) b _ (hupd l hdβU))] at h
  -- The curvature insertions into at least `K` right inputs vanish.
  have hK : ∑ n ∈ range (2 * K), ∑ l : Fin n,
      Mm.act i n b (Function.update (fun _ => β) l (dA β + β * β)) m =
        ∑ n ∈ range K, ∑ l : Fin n,
          Mm.act i n b (Function.update (fun _ => β) l (dA β + β * β)) m :=
    (sum_subset (range_subset_range.mpr (by omega)) fun n _ hn => sum_eq_zero fun l _ => by
      rw [hU i le_rfl n (by simpa using hn) b _ (hupd l hcU), LinearMap.zero_apply]).symm
  rwa [hK] at h

variable (β) in
/-- **The twisted operations satisfy the `A∞` relations of a left module.** Let `β` be a
Maurer–Cartan element, `d β + β * β = 0`, and suppose that for each number `i` of left inputs the
operations `m_{i,1,n}` vanish for all large `n` on every tuple of elements of a set `U` containing
`β` and `d β`. Then the twisted operations `m^β` satisfy the relations of a left `A∞` module over
`B`: the composites `m^β_{p+1}(b₁, …, b_p, m^β_{i-p+1}(b_{p+1}, …, bᵢ, m))`, the differential
terms and the product terms in the left inputs sum to zero. -/
theorem twistedLeftAct_stasheff (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (i : ℕ) (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), Mm.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff (Mm.twistedLeftAct β) dB i b m +
      ungradedStasheffMul (Mm.twistedLeftAct β) i b m = 0 := by
  -- One bound `K` serves for all numbers of left inputs up to `i`.
  obtain ⟨K, hv⟩ := exists_forall_le_forall_ge_act_apply_eq_zero Mm.act hU i
  -- A tuple with a zero entry is killed by multilinearity, so `0` may join `U`.
  have hv' (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K ≤ n) (b' : Fin p → B) (u : Fin n → A)
      (hu : ∀ l, u l ∈ insert 0 U) : Mm.act p n b' u = 0 := by
    by_cases h0 : ∃ l, u l = 0
    · obtain ⟨l, hl⟩ := h0
      exact (Mm.act p n b').map_coord_zero l hl
    · push Not at h0
      exact hv p hp n hn b' u fun l => (hu l).resolve_left (h0 l)
  have h := Mm.twistedLeftAct_stasheff_add_sum_eq_zero β (Set.mem_insert_of_mem _ hβU)
    (Set.mem_insert_of_mem _ hdβU) (hβ ▸ Set.mem_insert _ _) hv' b m
  simpa only [hβ, MultilinearMap.map_update_zero, LinearMap.zero_apply, sum_const_zero,
    add_zero] using h

variable (β) in
/-- **The bimodule twisted by a Maurer–Cartan element, as a module over the opposite algebra.**
Let `β` be a Maurer–Cartan element, `d β + β * β = 0`, and suppose that for each number `i` of
left inputs the operations `m_{i,1,n}` vanish for all large `n` on every tuple of elements of a set
`U` containing `β` and `d β`. Then the twisted operations `m^β`, which are the operations of a left
`A∞` module over `B` (`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`), make `M` an
`A∞` right module over `Bᵐᵒᵖ`: `m_{n+1}(m, c₁, …, cₙ) = m^β_{n+1}(unop cₙ, …, unop c₁, m)`, over
the differential `op ∘ d ∘ unop` of `Bᵐᵒᵖ`. -/
noncomputable def twistedLeftModule (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) M :=
  UngradedAInfinityRightModule.ofLeft (Mm.twistedLeftAct β)
    (Mm.twistedLeftAct_stasheff β hβ hβU hdβU hU)

/-- The operation `m_{n+1}(·, c₁, …, cₙ)` of the twisted module over `Bᵐᵒᵖ` is the twisted
operation `m^β_{n+1}(unop cₙ, …, unop c₁, ·)`. -/
@[simp]
theorem twistedLeftModule_act (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (Mm.twistedLeftModule β hβ hβU hdβU hU).act n c =
      Mm.twistedLeftAct β n fun l => unop (c (Fin.rev l)) := by
  rw [twistedLeftModule, UngradedAInfinityRightModule.ofLeft_act]

variable (β) in
/-- **Forgetting the left action.** With no left input, the twisted operation `m^β_1` is the
twisted differential of the underlying right module, `∑ₙ m_{0,1,n}(m, β, …, β)`. No finiteness is
needed: the two sides are the same sum, finite or not. -/
@[simp]
theorem twistedLeftAct_zero (b : Fin 0 → B) :
    Mm.twistedLeftAct β 0 b = Mm.toRightModule.twistedDifferential β := by
  set e := MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 => B)
    (M →ₗ[R] M)
  have h (n : ℕ) : ungradedBimoduleLeftFamily Mm.act n (fun _ => β) 0 =
      e (Mm.toRightModule.act n fun _ => β) :=
    MultilinearMap.ext fun b' => by
      simp only [e, ungradedBimoduleLeftFamily_apply, toRightModule_act,
        MultilinearMap.constLinearEquivOfIsEmpty_apply, MultilinearMap.constOfIsEmpty_apply,
        Function.const_apply, Subsingleton.elim b' Fin.elim0]
  rw [twistedLeftAct_def, finsum_congr h, ← AddEquivClass.map_finsum e,
    UngradedAInfinityRightModule.twistedDifferential_def]
  simp only [e, MultilinearMap.constLinearEquivOfIsEmpty_apply,
    MultilinearMap.constOfIsEmpty_apply, Function.const_apply]

end Twisted

/-! ### Strict units -/

section StrictUnit

variable {S T : Type*} {ιB : S → B} {ιA : T → A} {Mm}

/-- The twisted components `∑ₙ F_{i,1,n}(b, ·, β, …, β)` of a family `F` vanish on left inputs `b`
on which all its components vanish. -/
theorem finsum_leftFamily_apply_eq_zero {N : Type*} [AddCommGroup N] [Module R N]
    {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] N))}
    (β : A) {i : ℕ} {b : Fin i → B} (hF : ∀ j (a : Fin j → A), F i j b a = 0) :
    (∑ᶠ n, ungradedBimoduleLeftFamily F n (fun _ => β) i) b = 0 := by
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily F n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply]
    exact sum_eq_zero fun n _ => by rw [ungradedBimoduleLeftFamily_apply, hF]
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply]

/-- **Twisted operations of a strictly unital bimodule vanish on a left unit.** If `M` is strictly
unital, the twisted operation `m^β_{i+1}` with `i ≥ 2` vanishes as soon as one of its left inputs
is some `ιB s`. -/
theorem IsStrictlyUnital.twistedLeftAct_eq_zero (hMm : Mm.IsStrictlyUnital ιB ιA) (β : A) {i : ℕ}
    (hi : 2 ≤ i) {b : Fin i → B} {l : Fin i} {s : S} (hl : b l = ιB s) :
    Mm.twistedLeftAct β i b = 0 := by
  -- Every operation `m_{i,1,n}` with `i ≥ 2` vanishes on the left unit.
  rw [twistedLeftAct_def]
  exact finsum_leftFamily_apply_eq_zero β fun _ _ => hMm.act_eq_zero_of_left (by omega) _ hl

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- **Twisting path sums preserves the summands of the right units.** Let `F` be a family of
components from `M` to a bimodule `M'` with which the right unit `ιA t` commutes as with the
operations of a strictly unital bimodule
(`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act_zero`,
`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_act`), and `Fm` its family of
path sums over `X`. If `ιA t` is a right unit for the column `z` of the matrix `β` and
`m_{0,1,1}(φ z, ιA t) = φ z`, then the `z`-component of `∑ₙ Fm_{i,1,n}(b, φ, β, …, β)` is fixed by
`m'_{0,1,1}(·, ιA t)`. -/
theorem act_zero_one_finsum_leftFamily_matrix_apply {M' : Type*} [AddCommGroup M']
    [Module R M'] {Mm' : UngradedAInfinityBimodule dB dA M'}
    {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))}
    {Fm : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M'))}
    (hFm : ∀ i j, Fm i j = (ungradedMatrixAct X j).compMultilinearMap (F i j)) {t : T}
    (h0 : ∀ i (b : Fin i → B) (a : Fin 0 → A) (m : M),
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) =
        F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m))
    (hs : ∀ i n (b : Fin i → B) (a : Fin (n + 1) → A) (m : M),
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) =
        F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m)
    {β : Matrix X X A} {z : X} (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B)
    {φ : X → M} (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t)
        ((∑ᶠ n, ungradedBimoduleLeftFamily Fm n (fun _ => β) i) b φ z) =
      (∑ᶠ n, ungradedBimoduleLeftFamily Fm n (fun _ => β) i) b φ z := by
  -- The terms without right inputs commute with the right unit by `h0`, and along every path ending
  -- at `z` the others are fixed by it by `hs`.
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily Fm n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hFm, LinearMap.compMultilinearMap_apply,
      ungradedMatrixAct_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · cases n with
      | zero =>
        rw [Fin.last_zero] at hx
        subst hx
        rw [h0, hφ]
      | succ n =>
        have h := hβ (x (Fin.last n).castSucc)
        rw [← hx, ← Fin.succ_last] at h
        rw [hs, h, Function.update_eq_self]
    · exact map_zero _
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply,
      map_zero]

/-- **Twisting the matrix bimodule preserves the summands of the right units.** For a strictly
unital bimodule over a ring of characteristic two, let the unit `ιA t` be a cycle and a right unit
for the column `z` of the matrix `β`, `β y z * ιA t = β y z`. If `m_{0,1,1}(φ z, ιA t) = φ z`, then
also the `z`-component of every twisted operation `m^β_{i+1}(b, φ)` of the matrix bimodule is fixed
by `m_{0,1,1}(·, ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_matrix_twistedLeftAct_apply [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ιB ιA) {t : T} (ht : dA (ιA t) = 0) {β : Matrix X X A} {z : X}
    (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm.act 0 1 Fin.elim0 (fun _ => ιA t) ((Mm.matrix X).twistedLeftAct β i b φ z) =
      (Mm.matrix X).twistedLeftAct β i b φ z := by
  rw [twistedLeftAct_def]
  exact act_zero_one_finsum_leftFamily_matrix_apply X (Fm := (Mm.matrix X).act)
    (fun _ _ => by rw [matrix_act, matrixAct_def]) (fun _ => hMm.act_zero_one_act_zero ht)
    (fun _ _ => hMm.act_zero_one_act ht) hβ b hφ

end StrictUnit

end UngradedAInfinityBimodule

/-! ### Twisting morphisms and homotopies -/

namespace UngradedAInfinityBimoduleHom

open UngradedAInfinityBimodule

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B} {dA : A →ₗ[R] A}
  {Mm : UngradedAInfinityBimodule dB dA M} {Mm' : UngradedAInfinityBimodule dB dA M'}
  (β : A)

/-- The components of a morphism `f` of bimodules from `M` to `M'` **twisted by `β`** on the
right, `f^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ f_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`, as a multilinear map in
the left inputs. It is a finite sum when `f_{i,1,n}(·, ·, β, …, β)` vanishes for large `n`
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap_eq_sum`); otherwise this `finsum` is `0` by
convention. -/
noncomputable def twistedLeftMap (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M') :=
  ∑ᶠ n, ungradedBimoduleLeftFamily f.map n (fun _ => β) i

theorem twistedLeftMap_def (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) :
    f.twistedLeftMap β i = ∑ᶠ n, ungradedBimoduleLeftFamily f.map n (fun _ => β) i :=
  (rfl)

/-- When `f_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`, the twisted component `f^β_{i+1}` is the
sum of the components with fewer than `K` right inputs. -/
theorem twistedLeftMap_eq_sum (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, f.map i n b (fun _ => β) = 0) :
    f.twistedLeftMap β i = ∑ n ∈ range K, ungradedBimoduleLeftFamily f.map n (fun _ => β) i :=
  finsum_leftFamily_eq_sum β f.map h

/-- When `f_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`,
`f^β_{i+1}(b, m) = ∑_{n < K} f_{i,1,n}(b, m, β, …, β)`. -/
theorem twistedLeftMap_apply_eq_sum (f : UngradedAInfinityBimoduleHom Mm Mm') {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, f.map i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    f.twistedLeftMap β i b m = ∑ n ∈ range K, f.map i n b (fun _ => β) m := by
  rw [f.twistedLeftMap_eq_sum β h, _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply]

variable {β}

/-- Summed over at most `2 K` right inputs `β`, the left-hand sides of the relations of a family
`F` of components from `M` to `M'` are the left-hand sides of the relations of a morphism of left
modules for the twisted operations and the twisted family `T`, when `β` is a Maurer–Cartan element,
the operations and `F` vanish from `K` right inputs in `U` on, and `T` is the corresponding finite
sum. -/
private theorem sum_relation_const (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (T : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M')) {i K : ℕ}
    (hv : ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act p n b u = 0)
    (hv' : ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act p n b u = 0)
    (hvF : ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      F p n b u = 0)
    (hT : ∀ N₀, K ≤ N₀ → ∀ p ≤ i,
      T p = ∑ n ∈ range N₀, ungradedBimoduleLeftFamily F n (fun _ => β) p)
    (b : Fin i → B) (m : M) :
    ∑ N ∈ range (2 * K + 1), (ungradedBimoduleComp F Mm.act i N b (fun _ => β) m +
        ungradedBimoduleComp Mm'.act F i N b (fun _ => β) m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F N (fun _ => β)) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F N (fun _ => β)) i b m +
        ungradedStasheffDiff (fun n => F i n b) dA N (fun _ => β) m +
        ungradedStasheffMul (fun n => F i n b) N (fun _ => β) m) =
      ∑ p : Fin (i + 1), T p (fun l => b ⟨l, by omega⟩)
          (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ∑ p : Fin (i + 1), Mm'.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
          (T (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff T dB i b m + ungradedStasheffMul T i b m := by
  have hc (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K ≤ n) (b' : Fin p → B) :
      Mm.act p n b' (fun _ => β) = 0 := hv p hp n hn b' _ fun _ => hβU
  have hc' (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K ≤ n) (b' : Fin p → B) :
      Mm'.act p n b' (fun _ => β) = 0 := hv' p hp n hn b' _ fun _ => hβU
  have hcF (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K ≤ n) (b' : Fin p → B) :
      F p n b' (fun _ => β) = 0 := hvF p hp n hn b' _ fun _ => hβU
  have hTM (p : ℕ) (hp : p ≤ i) := Mm.twistedLeftAct_eq_sum β fun n hn => hc p hp n hn
  have hTM' (p : ℕ) (hp : p ≤ i) := Mm'.twistedLeftAct_eq_sum β fun n hn => hc' p hp n hn
  simp only [sum_add_distrib]
  rw [sum_ungradedBimoduleComp_const _ _ _ _ hcF hc (hT K le_rfl) hTM,
    sum_ungradedBimoduleComp_const _ _ _ _ hc' hcF hTM' (hT K le_rfl),
    sum_stasheffDiff_left_const _ _ (hT _ (by omega) i le_rfl),
    sum_stasheffMul_left_const _ _ (hT _ (by omega)), add_assoc _ _ (∑ N ∈ range (2 * K + 1),
      ungradedStasheffMul (fun n => F i n b) N (fun _ => β) m),
    ← sum_add_distrib (s := range (2 * K + 1)),
    sum_stasheff_right_const hβ _ (fun l => hvF i le_rfl _ (by omega) b _ fun t => by
      rcases eq_or_ne t l with rfl | ht
      · rwa [Function.update_self]
      · rwa [Function.update_of_ne ht]), add_zero]

/-- One bound for the number of right inputs from `U` at which the operations of `M` and `M'` and
the components of `F` vanish, uniform in the number `p ≤ i` of left inputs. -/
private theorem exists_forall_le_eq_zero₃ {U : Set A}
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (hUF : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      F i n b u = 0) (i K₀ : ℕ) :
    ∃ K, K₀ ≤ K ∧
      (∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
        Mm.act p n b u = 0) ∧
      (∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
        Mm'.act p n b u = 0) ∧
      ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → A), (∀ l, u l ∈ U) →
        F p n b u = 0 := by
  obtain ⟨K₁, h₁⟩ := exists_forall_le_forall_ge_act_apply_eq_zero Mm.act hU i
  obtain ⟨K₂, h₂⟩ := exists_forall_le_forall_ge_act_apply_eq_zero Mm'.act hU' i
  obtain ⟨K₃, h₃⟩ := exists_forall_le_forall_ge_act_apply_eq_zero F hUF i
  exact ⟨max K₀ (max K₁ (max K₂ K₃)), le_max_left _ _,
    fun p hp n hn => h₁ p hp n (by omega), fun p hp n hn => h₂ p hp n (by omega),
    fun p hp n hn => h₃ p hp n (by omega)⟩

variable (β) in
/-- **Twisted morphisms satisfy the relations of morphisms of left modules.** Let `β` be a
Maurer–Cartan element, `d β + β * β = 0`, and suppose that for each number of left inputs the
operations of `M` and `M'` and the components of a morphism `f` vanish for all large numbers of
right inputs from a set `U` containing `β` and `d β`. Then the twisted components `f^β` satisfy the
relations of a morphism of left `A∞` modules over `B` from `M` to `M'` with their twisted
operations: the composites `f^β_{p+1}(b₁, …, b_p, m^β_{i-p+1}(b_{p+1}, …, bᵢ, m))` and
`m'^β_{p+1}(b₁, …, b_p, f^β_{i-p+1}(b_{p+1}, …, bᵢ, m))`, the differential terms and the product
terms in the left inputs sum to zero. -/
theorem twistedLeftMap_stasheff (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (i : ℕ) (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), f.twistedLeftMap β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ∑ p : Fin (i + 1), Mm'.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (f.twistedLeftMap β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff (f.twistedLeftMap β) dB i b m +
      ungradedStasheffMul (f.twistedLeftMap β) i b m = 0 := by
  obtain ⟨K, -, hv, hv', hvf⟩ := exists_forall_le_eq_zero₃ hU hU' f.map hUf i 0
  rw [← sum_relation_const hβ hβU hdβU f.map _ hv hv' hvf fun N₀ hN₀ p hp =>
    f.twistedLeftMap_eq_sum β fun n hn b' => hvf p hp n (hN₀.trans hn) b' _ fun _ => hβU]
  exact sum_eq_zero fun N _ => f.stasheff i N b (fun _ => β) m

variable (β) in
/-- **The morphism of twisted modules.** Under the hypotheses of
`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap_stasheff`, a morphism `f` of bimodules from `M`
to `M'` twisted by the Maurer–Cartan element `β` is a morphism of `A∞` right modules over `Bᵐᵒᵖ`
between the bimodules twisted by `β` (`TauCeti.UngradedAInfinityBimodule.twistedLeftModule`), with
`f_{n+1}(m, c₁, …, cₙ) = f^β_{n+1}(unop cₙ, …, unop c₁, m)`. -/
noncomputable def twistedLeftModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0) :
    UngradedAInfinityRightModuleHom (Mm.twistedLeftModule β hβ hβU hdβU hU)
      (Mm'.twistedLeftModule β hβ hβU hdβU hU') :=
  UngradedAInfinityRightModuleHom.ofLeft (Mm.twistedLeftModule_act hβ hβU hdβU hU)
    (Mm'.twistedLeftModule_act hβ hβU hdβU hU') (f.twistedLeftMap β)
    (f.twistedLeftMap_stasheff β hβ hβU hdβU hU hU' hUf)

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of the morphism of twisted modules over `Bᵐᵒᵖ` is the
twisted component `f^β_{n+1}(unop cₙ, …, unop c₁, ·)`. -/
@[simp]
theorem twistedLeftModuleHom_map (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (f.twistedLeftModuleHom β hβ hβU hdβU hU hU' hUf).map n c =
      f.twistedLeftMap β n fun l => unop (c (Fin.rev l)) :=
  UngradedAInfinityRightModuleHom.ofLeft_map _ _ _ _ n c

/-- With no left input, the twisted component of the identity morphism is the identity. -/
@[simp]
theorem twistedLeftMap_id_zero [CharP R 2] (β : A) (b : Fin 0 → B) (m : M) :
    (id Mm).twistedLeftMap β 0 b m = m := by
  rw [(id Mm).twistedLeftMap_apply_eq_sum β (K := 1) fun n hn b' => by
    rw [id_map_eq_zero (by omega), zero_apply, zero_apply], sum_range_one, id_map_zero_zero]

/-- The twisted components of the identity morphism with a left input vanish. -/
@[simp]
theorem twistedLeftMap_id_add_one [CharP R 2] (β : A) (i : ℕ) :
    (id Mm).twistedLeftMap β (i + 1) = 0 := by
  rw [(id Mm).twistedLeftMap_eq_sum β (K := 0) fun n _ b' => by
    rw [id_map_add_one, zero_apply, zero_apply], sum_range_zero]

/-- **The identity morphism twists to the identity.** -/
@[simp]
theorem twistedLeftModuleHom_id [CharP R 2] (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hUid : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      (id Mm).map i n b u = 0) :
    (id Mm).twistedLeftModuleHom β hβ hβU hdβU hU hU hUid =
      UngradedAInfinityRightModuleHom.id (Mm.twistedLeftModule β hβ hβU hdβU hU) := by
  ext n c m
  rcases n with _ | n
  · rw [twistedLeftModuleHom_map, twistedLeftMap_id_zero,
      UngradedAInfinityRightModuleHom.id_map_zero]
  · simp only [twistedLeftModuleHom_map, twistedLeftMap_id_add_one,
      UngradedAInfinityRightModuleHom.id_map_add_one, zero_apply, LinearMap.zero_apply]

section Comp

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityBimodule dB dA M''}

/-- **Twisting commutes with composition.** Over a ring of characteristic two, let `f` and `g` be
morphisms of bimodules from `M` to `M'` and from `M'` to `M''`, whose components vanish for all
large numbers of right inputs, for each number of left inputs, on every tuple of elements of a set
`U` containing `β`. Then the twisted components of the composite are the composites of the twisted
components,
`(g ∘ f)^β_{i+1}(b, m) = ∑_p g^β_{p+1}(b₁, …, b_p, f^β_{i-p+1}(b_{p+1}, …, bᵢ, m))`: splitting the
right inputs `β, …, β` of `g ∘ f` between `f` and `g` sums over the numbers of right inputs of each
separately. No Maurer–Cartan condition on `β` is needed. -/
theorem twistedLeftMap_comp [CharP R 2] (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') {U : Set A} (hβU : β ∈ U)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (hUg : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map i n b u = 0)
    (i : ℕ) (b : Fin i → B) (m : M) :
    (g.comp f).twistedLeftMap β i b m =
      ∑ p : Fin (i + 1), g.twistedLeftMap β p (fun l => b ⟨l, by omega⟩)
        (f.twistedLeftMap β (i - p) (fun l => b ⟨p + l, by omega⟩) m) := by
  -- One bound `K` serves `f` and `g` for all numbers of left inputs up to `i`.
  obtain ⟨Kf, hKf⟩ := exists_forall_le_forall_ge_act_apply_eq_zero f.map hUf i
  obtain ⟨Kg, hKg⟩ := exists_forall_le_forall_ge_act_apply_eq_zero g.map hUg i
  have hf (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : max Kf Kg ≤ n) (b' : Fin p → B) :
      f.map p n b' (fun _ => β) = 0 :=
    hKf p hp n (le_of_max_le_left hn) b' _ fun _ => hβU
  have hg (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : max Kf Kg ≤ n) (b' : Fin p → B) :
      g.map p n b' (fun _ => β) = 0 :=
    hKg p hp n (le_of_max_le_right hn) b' _ fun _ => hβU
  -- The composite vanishes from `2 K + 1` right inputs on: one of `f` and `g` gets `K` of them.
  have hgf (n : ℕ) (hn : 2 * max Kf Kg + 1 ≤ n) (b' : Fin i → B) :
      (g.comp f).map i n b' (fun _ => β) = 0 :=
    comp_map_apply_eq_zero g f (K := max Kf Kg) (K' := max Kf Kg)
      (fun p hp n hn => hKf p hp n (le_of_max_le_left hn))
      (fun p hp n hn => hKg p hp n (le_of_max_le_right hn)) (by omega) b' _ fun _ => hβU
  rw [(g.comp f).twistedLeftMap_apply_eq_sum β hgf]
  simp only [comp_map_apply]
  exact sum_ungradedBimoduleComp_const g.map f.map (g.twistedLeftMap β) (f.twistedLeftMap β) hg hf
    (fun p hp => g.twistedLeftMap_eq_sum β fun n hn b' => hg p hp n hn b')
    (fun p hp => f.twistedLeftMap_eq_sum β fun n hn b' => hf p hp n hn b') b m

/-- **The morphism of twisted modules of a composite is the composite.** Under the hypotheses of
`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom` for `f` and `g`, the morphism of
twisted modules over `Bᵐᵒᵖ` of `g ∘ f` is the composite of those of `g` and `f`. The boundedness
hypothesis for `g ∘ f` follows from those for `f` and `g`
(`TauCeti.UngradedAInfinityBimoduleHom.exists_comp_map_apply_eq_zero`). -/
theorem twistedLeftModuleHom_comp [CharP R 2] (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hU'' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm''.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (hUg : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map i n b u = 0) :
    (g.comp f).twistedLeftModuleHom β hβ hβU hdβU hU hU''
        (exists_comp_map_apply_eq_zero g f hUf hUg) =
      (g.twistedLeftModuleHom β hβ hβU hdβU hU' hU'' hUg).comp
        (f.twistedLeftModuleHom β hβ hβU hdβU hU hU' hUf) := by
  ext n c m
  rw [twistedLeftModuleHom_map, UngradedAInfinityRightModuleHom.comp_map_apply,
    sum_comp_op (g.twistedLeftMap β) _ (g.twistedLeftModuleHom_map hβ hβU hdβU hU' hU'' hUg)
      (f.twistedLeftMap β) _ (f.twistedLeftModuleHom_map hβ hβU hdβU hU hU' hUf)]
  exact twistedLeftMap_comp g f hβU hUf hUg n _ m

end Comp

namespace Homotopy

variable {f g : UngradedAInfinityBimoduleHom Mm Mm'}

variable (β) in
/-- The components of a homotopy `H` of bimodule morphisms **twisted by `β`** on the right,
`h^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ h_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`, as a multilinear map in the left
inputs; `0` by convention when this sum is infinite. -/
noncomputable def twistedLeftMap (H : Homotopy f g) (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M') :=
  ∑ᶠ n, ungradedBimoduleLeftFamily H.map n (fun _ => β) i

variable (β) in
theorem twistedLeftMap_def (H : Homotopy f g) (i : ℕ) :
    H.twistedLeftMap β i = ∑ᶠ n, ungradedBimoduleLeftFamily H.map n (fun _ => β) i :=
  (rfl)

variable (β) in
/-- When `h_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`, the twisted component `h^β_{i+1}` is the
sum of the components with fewer than `K` right inputs. -/
theorem twistedLeftMap_eq_sum (H : Homotopy f g) {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, H.map i n b (fun _ => β) = 0) :
    H.twistedLeftMap β i = ∑ n ∈ range K, ungradedBimoduleLeftFamily H.map n (fun _ => β) i :=
  finsum_leftFamily_eq_sum β H.map h

variable (β) in
/-- When `h_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`,
`h^β_{i+1}(b, m) = ∑_{n < K} h_{i,1,n}(b, m, β, …, β)`. -/
theorem twistedLeftMap_apply_eq_sum (H : Homotopy f g) {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, H.map i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    H.twistedLeftMap β i b m = ∑ n ∈ range K, H.map i n b (fun _ => β) m := by
  rw [H.twistedLeftMap_eq_sum β h, _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply]

variable (β) in
/-- **Twisted homotopies satisfy the relations of homotopies of morphisms of left modules.** Under
the hypotheses of `TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap_stasheff` for `f`, `g` and
the components of a homotopy `H` between them, the relations of a morphism of left modules for the
twisted components `h^β` sum to `f^β_{i+1} + g^β_{i+1}`. -/
theorem twistedLeftMap_stasheff (H : Homotopy f g) (hβ : dA β + β * β = 0) {U : Set A}
    (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (hUg : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map i n b u = 0)
    (hUH : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      H.map i n b u = 0)
    (i : ℕ) (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), H.twistedLeftMap β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ∑ p : Fin (i + 1), Mm'.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (H.twistedLeftMap β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff (H.twistedLeftMap β) dB i b m +
      ungradedStasheffMul (H.twistedLeftMap β) i b m =
    f.twistedLeftMap β i b m + g.twistedLeftMap β i b m := by
  -- One bound `K` for the operations, `H`, `f` and `g`.
  obtain ⟨Kf, hKf⟩ := hUf i
  obtain ⟨Kg, hKg⟩ := hUg i
  obtain ⟨K, hK, hv, hv', hvH⟩ := exists_forall_le_eq_zero₃ hU hU' H.map hUH i (max Kf Kg)
  rw [← sum_relation_const hβ hβU hdβU H.map _ hv hv' hvH fun N₀ hN₀ p hp =>
    H.twistedLeftMap_eq_sum β fun n hn b' => hvH p hp n (hN₀.trans hn) b' _ fun _ => hβU,
    sum_congr rfl fun N _ => H.stasheff i N b (fun _ => β) m, sum_add_distrib,
    f.twistedLeftMap_apply_eq_sum β (K := 2 * K + 1) fun n hn b' =>
      hKf n (by omega) b' _ fun _ => hβU,
    g.twistedLeftMap_apply_eq_sum β (K := 2 * K + 1) fun n hn b' =>
      hKg n (by omega) b' _ fun _ => hβU]

variable (β) in
/-- **The homotopy of twisted modules.** Under the hypotheses of
`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap_stasheff`, a homotopy `H` between
morphisms `f` and `g` of bimodules twisted by the Maurer–Cartan element `β` is a homotopy between
the morphisms of twisted modules over `Bᵐᵒᵖ`
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftModuleHom`) of `f` and `g`, with
`h_{n+1}(m, c₁, …, cₙ) = h^β_{n+1}(unop cₙ, …, unop c₁, m)`. -/
noncomputable def twistedLeftModuleHomotopy (H : Homotopy f g) (hβ : dA β + β * β = 0)
    {U : Set A} (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (hUg : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map i n b u = 0)
    (hUH : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      H.map i n b u = 0) :
    UngradedAInfinityRightModuleHom.Homotopy (f.twistedLeftModuleHom β hβ hβU hdβU hU hU' hUf)
      (g.twistedLeftModuleHom β hβ hβU hdβU hU hU' hUg) :=
  UngradedAInfinityRightModuleHom.Homotopy.ofLeft (Mm.twistedLeftModule_act hβ hβU hdβU hU)
    (Mm'.twistedLeftModule_act hβ hβU hdβU hU') (f.twistedLeftMap β)
    (f.twistedLeftModuleHom_map hβ hβU hdβU hU hU' hUf) (g.twistedLeftMap β)
    (g.twistedLeftModuleHom_map hβ hβU hdβU hU hU' hUg) (H.twistedLeftMap β)
    (H.twistedLeftMap_stasheff β hβ hβU hdβU hU hU' hUf hUg hUH)

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy of twisted modules over `Bᵐᵒᵖ` is the
twisted component `h^β_{n+1}(unop cₙ, …, unop c₁, ·)`. -/
@[simp]
theorem twistedLeftModuleHomotopy_map (H : Homotopy f g) (hβ : dA β + β * β = 0)
    {U : Set A} (hβU : β ∈ U) (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (hU' : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm'.act i n b u = 0)
    (hUf : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      f.map i n b u = 0)
    (hUg : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      g.map i n b u = 0)
    (hUH : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      H.map i n b u = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (H.twistedLeftModuleHomotopy β hβ hβU hdβU hU hU' hUf hUg hUH).map n c =
      H.twistedLeftMap β n fun l => unop (c (Fin.rev l)) :=
  UngradedAInfinityRightModuleHom.Homotopy.ofLeft_map _ _ (f.twistedLeftMap β) _
    (g.twistedLeftMap β) _ (H.twistedLeftMap β) _ n c

end Homotopy

end UngradedAInfinityBimoduleHom

end TauCeti
