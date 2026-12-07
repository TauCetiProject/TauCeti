/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite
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
inputs, on the tuples of elements of a set containing `β` and `d β`.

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

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct`: the operations twisted by `β`.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftModule`: under the boundedness hypothesis, the
  twisted operations as an `A∞` right module over `Bᵐᵒᵖ`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum`: the twisted operations as
  finite sums.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`: the twisted operations satisfy the
  `A∞` relations of a left module.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftModule_act`: the operations of the module over
  `Bᵐᵒᵖ` are the twisted operations on the reversed, unopposed inputs.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_zero`: with no left input, the twisted
  operation is the twisted differential of the underlying right module.
* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.twistedLeftAct_eq_zero`: for a strictly
  unital bimodule, the twisted operations with at least two left inputs vanish on a left unit.
* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_matrix_twistedLeftAct_apply`:
  twisting the matrix bimodule of a strictly unital bimodule preserves the summands of the right
  units.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, and their boundedness hypotheses).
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

/-- When `m_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`, the twisted operation `m^β_{i+1}` is the
sum of the operations with fewer than `K` right inputs. -/
theorem twistedLeftAct_eq_sum {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) :
    Mm.twistedLeftAct β i = ∑ n ∈ range K, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Function.mem_support] at hn
  rw [coe_range, Set.mem_Iio]
  by_contra hKn
  exact hn (MultilinearMap.ext fun b => by
    rw [ungradedBimoduleLeftFamily_apply, h n (not_lt.mp hKn) b, _root_.zero_apply])

/-- When `m_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`,
`m^β_{i+1}(b, m) = ∑_{n < K} m_{i,1,n}(b, m, β, …, β)`. -/
theorem twistedLeftAct_apply_eq_sum {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    Mm.twistedLeftAct β i b m = ∑ n ∈ range K, Mm.act i n b (fun _ => β) m := by
  rw [Mm.twistedLeftAct_eq_sum β h, _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply]

variable {β}

/-- The composite terms of the relations of `M` with right inputs `β, …, β`, summed over at most
`2 K` right inputs, are the composites of the twisted operations, when the operations with at
least `K` right inputs `β` vanish. -/
private theorem sum_stasheffComp_const {i K : ℕ}
    (hc : ∀ p ≤ i, ∀ n, K ≤ n → ∀ b : Fin p → B, Mm.act p n b (fun _ => β) = 0)
    (b : Fin i → B) (m : M) :
    ∑ N ∈ range (2 * K + 1), ungradedBimoduleComp Mm.act Mm.act i N b (fun _ => β) m =
      ∑ p : Fin (i + 1), Mm.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) := by
  simp only [ungradedBimoduleComp_def]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hp := p.isLt
  set f : ℕ → ℕ → M := fun q r => Mm.act p r (fun l => b ⟨l, by omega⟩) (fun _ => β)
    (Mm.act (i - p) q (fun l => b ⟨p + l, by omega⟩) (fun _ => β) m) with hf
  have hN (N : ℕ) : ∑ q : Fin (N + 1), Mm.act p (N - q) (fun l => b ⟨l, by omega⟩)
      (fun _ => β) (Mm.act (i - p) q (fun l => b ⟨p + l, by omega⟩) (fun _ => β) m) =
        ∑ q ∈ range (N + 1), f q (N - q) :=
    Fin.sum_univ_eq_sum_range (fun q => f q (N - q)) (N + 1)
  have hfi (q r : ℕ) (hq : K ≤ q) : f q r = 0 := by
    simp [hf, hc (i - p) (by omega) q hq]
  have hfj (q r : ℕ) (hr : K ≤ r) : f q r = 0 := by
    simp [hf, hc p (by omega) r hr]
  rw [sum_congr rfl fun N _ => hN N, sum_range_triangle_two_mul_add_one K f hfi hfj,
    Mm.twistedLeftAct_apply_eq_sum β (hc (i - p) (by omega)),
    Mm.twistedLeftAct_eq_sum β (hc p (by omega)), _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply, map_sum]
  rw [sum_comm]

/-- The differential terms in the left inputs of the relations of `M` with right inputs
`β, …, β`, summed over at least `K` right inputs, are those of the twisted operations, when the
operations with at least `K` right inputs `β` vanish. -/
private theorem sum_stasheffDiff_left_const {i K N₀ : ℕ} (hK : K ≤ N₀)
    (hc : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    ∑ N ∈ range N₀, ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act N (fun _ => β)) dB
        i b m = ungradedStasheffDiff (Mm.twistedLeftAct β) dB i b m := by
  simp only [ungradedStasheffDiff_apply, ungradedBimoduleLeftFamily_apply]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Mm.twistedLeftAct_apply_eq_sum β fun n hn => hc n (hK.trans hn)]

/-- The product terms in the left inputs of the relations of `M` with right inputs `β, …, β`,
summed over at least `K` right inputs, are those of the twisted operations, when the operations
with at least `K` right inputs `β` vanish. -/
private theorem sum_stasheffMul_left_const {i K N₀ : ℕ} (hK : K ≤ N₀)
    (hc : ∀ p ≤ i, ∀ n, K ≤ n → ∀ b : Fin p → B, Mm.act p n b (fun _ => β) = 0)
    (b : Fin i → B) (m : M) :
    ∑ N ∈ range N₀, ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act N (fun _ => β)) i b m =
      ungradedStasheffMul (Mm.twistedLeftAct β) i b m := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [ungradedStasheffMul_succ_apply, ungradedBimoduleLeftFamily_apply]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Mm.twistedLeftAct_apply_eq_sum β fun n hn => hc i (by omega) n (hK.trans hn)]

/-- The terms in the right inputs of the relations of `M` with right inputs `β, …, β`, summed over
at most `N₀` right inputs, vanish when `β` is a Maurer–Cartan element and the differential terms
with `N₀` right inputs vanish: the differential terms with `n` right inputs and the product terms
with `n + 1` right inputs combine into insertions of `d β + β * β = 0`. -/
private theorem sum_stasheff_right_const (hβ : dA β + β * β = 0) {i N₀ : ℕ} (b : Fin i → B)
    (hlast : ∀ l : Fin N₀, Mm.act i N₀ b (Function.update (fun _ => β) l (dA β)) = 0) (m : M) :
    ∑ N ∈ range (N₀ + 1), (ungradedStasheffDiff (fun n => Mm.act i n b) dA N (fun _ => β) m +
      ungradedStasheffMul (fun n => Mm.act i n b) N (fun _ => β) m) = 0 := by
  rw [sum_add_distrib, sum_range_succ, sum_range_succ' (fun N =>
    ungradedStasheffMul (fun n => Mm.act i n b) N (fun _ => β) m), ungradedStasheffMul_zero_apply,
    add_zero, ungradedStasheffDiff_apply]
  simp only [hlast, LinearMap.zero_apply, sum_const_zero, add_zero, ungradedStasheffDiff_apply,
    ungradedStasheffMul_succ_apply, Fin.contractNth_castSucc_const, ← sum_add_distrib]
  refine sum_eq_zero fun N _ => sum_eq_zero fun l _ => ?_
  rw [← LinearMap.add_apply, ← MultilinearMap.map_update_add, hβ,
    (Mm.act i N b).map_coord_zero l (Function.update_self _ _ _), LinearMap.zero_apply]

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
  choose K hK using hU
  -- One bound `K'` serves for all numbers of left inputs up to `i`.
  set K' := (range (i + 1)).sup K
  have hv (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K' ≤ n) :=
    hK p n ((le_sup (mem_range.mpr (Nat.lt_succ_of_le hp))).trans hn)
  have hc (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K' ≤ n) (b' : Fin p → B) :
      Mm.act p n b' (fun _ => β) = 0 :=
    hv p hp n hn b' _ fun _ => hβU
  -- The relations with at most `2 K'` right inputs `β`, summed.
  have h := sum_eq_zero (s := range (2 * K' + 1)) fun N _ => Mm.stasheff i N b (fun _ => β) m
  simp only [sum_add_distrib] at h
  rw [Mm.sum_stasheffComp_const hc, Mm.sum_stasheffDiff_left_const (by omega) (hc i le_rfl),
    Mm.sum_stasheffMul_left_const (by omega) hc, add_assoc, ← sum_add_distrib,
    Mm.sum_stasheff_right_const hβ b (fun l => hv i le_rfl _ (by omega) b _ fun t => by
      rcases eq_or_ne t l with rfl | ht
      · rwa [Function.update_self]
      · rwa [Function.update_of_ne ht]), add_zero] at h
  exact h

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

/-- **Twisted operations of a strictly unital bimodule vanish on a left unit.** If `M` is strictly
unital, the twisted operation `m^β_{i+1}` with `i ≥ 2` vanishes as soon as one of its left inputs
is some `ιB s`. -/
theorem IsStrictlyUnital.twistedLeftAct_eq_zero (hMm : Mm.IsStrictlyUnital ιB ιA) (β : A) {i : ℕ}
    (hi : 2 ≤ i) {b : Fin i → B} {l : Fin i} {s : S} (hl : b l = ιB s) :
    Mm.twistedLeftAct β i b = 0 := by
  -- Every operation `m_{i,1,n}` with `i ≥ 2` vanishes on the left unit.
  rw [twistedLeftAct_def]
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply]
    refine sum_eq_zero fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hMm.act_eq_zero_of_left (by omega) _ hl]
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply]

variable (X : Type*) [Fintype X] [DecidableEq X]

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
  -- The terms without right inputs commute with `m_{0,1,1}(·, ιA t)` by `act_zero_one_act_zero`,
  -- and along every path ending at `z` the others are fixed by it by `act_zero_one_act`.
  rw [twistedLeftAct_def]
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily (Mm.matrix X).act n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, matrix_act, matrixAct_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · cases n with
      | zero =>
        rw [Fin.last_zero] at hx
        subst hx
        rw [hMm.act_zero_one_act_zero ht, hφ]
      | succ n =>
        have h := hβ (x (Fin.last n).castSucc)
        rw [← hx, ← Fin.succ_last] at h
        rw [hMm.act_zero_one_act ht, h, Function.update_eq_self]
    · exact map_zero _
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply,
      map_zero]

end StrictUnit

end UngradedAInfinityBimodule

end TauCeti
