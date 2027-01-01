/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Coefficient extraction, cyclic invariance and adjacent exchanges for alternating maps

Putting a linear combination `∑ j ∈ s, e j • v j` in place of the `i`-th argument `v i` of an
alternating map, for `i ∈ s`, multiplies its value on `v` by `e i`: every other term of the sum
repeats an argument, so its contribution vanishes. Over a basis, this reads off the `i`-th
coordinate of a vector put in place of the `i`-th basis vector.

An alternating map is unchanged by a permutation of its arguments of sign `1`; in particular, an
alternating map of four arguments is unchanged by a cyclic permutation of its last three
arguments. Conversely, when `2` is invertible, a function of `n + 1` arguments that changes sign
under each exchange of two adjacent arguments vanishes when two of its arguments agree.

## Main results

* `AlternatingMap.map_update_sum_smul`: putting `∑ j ∈ s, e j • v j` in place of `v i`, for
  `i ∈ s`, multiplies the value of an alternating map by `e i`.
* `AlternatingMap.map_insertNth_of_semiring`: moving the initial argument to slot `p` contributes
  a sign of `(-1) ^ p` whenever the codomain is an additive group.
* `AlternatingMap.map_perm_of_sign_eq_one`: an alternating map is invariant under a permutation of
  its arguments of sign `1`.
* `AlternatingMap.map_fin_four_cycle`: an alternating map of four arguments is invariant under a
  cyclic permutation of its last three arguments.
* `AlternatingMap.exists_map_eq_units_smul`: if every vector of an injective family `w` is a vector
  of a family `v` indexed by the same finite type, an alternating map takes the same value on `v`
  and on `w` up to sign.
* `TauCeti.apply_eq_zero_of_comp_swap_castSucc_succ_eq_neg`: when `2` is invertible, a function of
  `n + 1` arguments that changes sign under adjacent exchanges vanishes when two arguments agree.
* `AlternatingMap.map_vecCons_self` and `AlternatingMap.map_vecCons_swap`: an alternating map of
  a pair vanishes on `![x, x]` and changes sign when the two vectors are exchanged.
* `AlternatingMap.map_update_comp_swap_add`: putting `x` in place of the argument `i`, or in place
  of the argument `j` after exchanging the arguments `i` and `j`, gives values that add up to zero.
* `AlternatingMap.map_update_eq_smul_of_map_update_zero_eq_smul`: a rule for applying a self-map
  to the first argument of an alternating map, multiplying its value by a scalar, holds for every
  argument.
* `AlternatingMap.constLinearEquivOfIsEmpty_symm_apply_nil`: the inverse constant-map equivalence
  evaluates an alternating map indexed by `Fin 0` on the empty tuple.
* `AlternatingMap.domDomCongr_neg`, `AlternatingMap.domDomCongr_sub` and
  `AlternatingMap.domDomCongr_finCongr_domDomCongr_finCongr`: reindexing the arguments commutes
  with negation and subtraction, and successive identifications of `Fin n` with `Fin m` along
  equalities compose.
-/

public section

namespace AlternatingMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Putting the linear combination `∑ j ∈ s, e j • v j` in place of `v i`, for `i ∈ s`, multiplies
the value of an alternating map by `e i`: every other term repeats an argument. -/
@[simp]
theorem map_update_sum_smul [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) {s : Finset ι}
    {i : ι} (hi : i ∈ s) (e : ι → R) :
    f (Function.update v i (∑ j ∈ s, e j • v j)) = e i • f v := by
  rw [f.map_update_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
    rw [f.map_update_smul, f.map_update_self _ hji.symm, smul_zero], f.map_update_smul,
    Function.update_eq_self]

/-- Moving the first argument to slot `p` multiplies the value by `(-1) ^ p`.
This extends Mathlib's `AlternatingMap.map_insertNth` to arbitrary semirings. Only the
codomain needs additive inverses for the sign action. -/
theorem map_insertNth_of_semiring {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (p : Fin (n + 1)) (x : M) (v : Fin n → M) :
    f (p.insertNth x v) = (-1 : ℤ) ^ (p : ℕ) • f (Matrix.vecCons x v) := by
  simpa [Fin.cons_comp_cycleRange, Units.smul_def, Matrix.vecCons] using
    f.map_perm (Fin.cons x v) (Fin.cycleRange p)

/-- An alternating map is invariant under a permutation of its arguments of sign `1`. -/
theorem map_perm_of_sign_eq_one {N : Type*} [AddCommGroup N] [Module R N] [DecidableEq ι]
    [Fintype ι] (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) {σ : Equiv.Perm ι}
    (hσ : Equiv.Perm.sign σ = 1) : f (v ∘ σ) = f v := by
  rw [f.map_perm, hσ, one_smul]

/-- An alternating map of four arguments is invariant under a cyclic permutation of its last three
arguments: `f (a, v, w, u) = f (a, u, v, w)`. This is `map_perm_of_sign_eq_one` for a
three-cycle. -/
theorem map_fin_four_cycle {N : Type*} [AddCommGroup N] [Module R N] (f : M [⋀^Fin 4]→ₗ[R] N)
    (a u v w : M) : f ![a, v, w, u] = f ![a, u, v, w] := by
  have e : ![a, v, w, u] =
      ![a, u, v, w] ∘ (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) := by
    ext j
    fin_cases j <;> rfl
  rw [e, f.map_perm_of_sign_eq_one _ (by decide)]

/-- An alternating map of a pair vanishes when the two vectors agree. -/
@[simp]
theorem map_vecCons_self (f : M [⋀^Fin 2]→ₗ[R] N) (x : M) : f ![x, x] = 0 :=
  f.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl Fin.zero_ne_one

/-- An alternating map of a pair changes sign when the two vectors are exchanged. -/
theorem map_vecCons_swap {N : Type*} [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N)
    (x y : M) : f ![x, y] = -f ![y, x] := by
  simpa using f.map_swap ![y, x] (i := 0) (j := 1) Fin.zero_ne_one

/-- Putting `x` in place of the argument `i` of an alternating map, or in place of the argument `j`
after exchanging the arguments `i` and `j`, gives values that add up to zero. In particular both
values have additive inverses, also when the codomain is only an additive monoid. -/
theorem map_update_comp_swap_add [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) {i j : ι}
    (hij : i ≠ j) (x : M) :
    f (Function.update (v ∘ Equiv.swap i j) j x) + f (Function.update v i x) = 0 := by
  have hcomp : Function.update (v ∘ Equiv.swap i j) j x =
      Function.update v i x ∘ Equiv.swap i j := by
    rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
  rw [hcomp, f.map_swap_add _ hij]

/-- If every vector of an injective family `w` is a vector of the family `v`, indexed by the same
finite type, then `v` is `w` reordered, so an alternating map takes the same value on `v` and on
`w` up to sign. -/
theorem exists_map_eq_units_smul {N : Type*} [AddCommGroup N] [Module R N] [Finite ι]
    (f : M [⋀^ι]→ₗ[R] N) {v w : ι → M} (hw : Function.Injective w)
    (h : ∀ i, ∃ j, v j = w i) : ∃ ε : ℤˣ, f v = ε • f w := by
  classical
  have := Fintype.ofFinite ι
  choose g hg using h
  have hg' : g.Injective := fun i i' hii' ↦ hw (by rw [← hg, ← hg, hii'])
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg')
  have hvw : v = w ∘ σ.symm := funext fun j ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact hg i
  exact ⟨Equiv.Perm.sign σ.symm, by rw [hvw, f.map_perm]⟩

/-- The inverse of the constant-map equivalence evaluates an alternating map indexed by
`Fin 0` on the empty tuple. -/
theorem constLinearEquivOfIsEmpty_symm_apply_nil {R M N : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (ω : M [⋀^Fin 0]→ₗ[R] N) :
    (constLinearEquivOfIsEmpty (ι := Fin 0)).symm ω = ω ![] := by
  rw [constLinearEquivOfIsEmpty_symm_apply, Subsingleton.elim (0 : Fin 0 → M) ![]]

/-- Reindexing the arguments commutes with negation. -/
@[simp]
theorem domDomCongr_neg {N ι' : Type*} [AddCommGroup N] [Module R N] (σ : ι ≃ ι')
    (f : M [⋀^ι]→ₗ[R] N) : (-f).domDomCongr σ = -f.domDomCongr σ :=
  map_neg (domDomCongrEquiv σ) f

/-- Reindexing the arguments commutes with subtraction. -/
@[simp]
theorem domDomCongr_sub {N ι' : Type*} [AddCommGroup N] [Module R N] (σ : ι ≃ ι')
    (f g : M [⋀^ι]→ₗ[R] N) : (f - g).domDomCongr σ = f.domDomCongr σ - g.domDomCongr σ :=
  map_sub (domDomCongrEquiv σ) f g

/-- Two successive identifications of `Fin n` with `Fin m` and of `Fin m` with `Fin p` along
equalities of the numbers of arguments compose to the identification along `n = p`. -/
@[simp]
theorem domDomCongr_finCongr_domDomCongr_finCongr {n m p : ℕ} (h₁ : n = m) (h₂ : m = p)
    (f : M [⋀^Fin n]→ₗ[R] N) :
    (f.domDomCongr (finCongr h₁)).domDomCongr (finCongr h₂) =
      f.domDomCongr (finCongr (h₁.trans h₂)) :=
  (rfl)

/-- A rule for applying a self-map `J` to the first argument of an alternating map, multiplying its
value by a scalar `c`, holds for every argument: a transposition moves argument `i` to the first
place and changes the sign on both sides. -/
theorem map_update_eq_smul_of_map_update_zero_eq_smul {N S : Type*} [AddCommGroup N] [Module R N]
    [Monoid S] [DistribMulAction S N] {k : ℕ} (f : M [⋀^Fin (k + 1)]→ₗ[R] N) {J : M → M} {c : S}
    (h : ∀ v : Fin (k + 1) → M, f (Function.update v 0 (J (v 0))) = c • f v)
    (v : Fin (k + 1) → M) (i : Fin (k + 1)) :
    f (Function.update v i (J (v i))) = c • f v := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact h v
  · have := h (v ∘ Equiv.swap 0 i)
    rw [f.map_swap v hi.symm, Function.comp_apply, Equiv.swap_apply_left, smul_neg] at this
    rw [← neg_inj, ← this, ← f.map_swap _ hi.symm, Function.update_comp_equiv]
    simp

end AlternatingMap

namespace TauCeti

/-- A function of `n + 1` arguments that changes sign whenever two adjacent arguments are
exchanged vanishes when two of its arguments agree, provided `2` is invertible in a ring acting
on its values. Adjacent transpositions generate all permutations
(`Equiv.Perm.mclosure_swap_castSucc_succ`), so the function changes sign under the
transposition of the two equal arguments, which fixes `v`. This is how a multilinear map that is
antisymmetric under adjacent exchanges is shown to be alternating. -/
theorem apply_eq_zero_of_comp_swap_castSucc_succ_eq_neg {n : ℕ} {α R N : Type*} [Semiring R]
    [Invertible (2 : R)] [AddCommGroup N] [Module R N] {f : (Fin (n + 1) → α) → N}
    (hf : ∀ (v : Fin (n + 1) → α) (i : Fin n), f (v ∘ Equiv.swap i.castSucc i.succ) = -f v)
    {v : Fin (n + 1) → α} {i j : Fin (n + 1)} (hv : v i = v j) (hij : i ≠ j) : f v = 0 := by
  -- `f` transforms under every permutation by its sign.
  have hperm (σ : Equiv.Perm (Fin (n + 1))) : ∀ w, f (w ∘ σ) = Equiv.Perm.sign σ • f w := by
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | mem _ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      intro w
      rw [hf, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne, Units.neg_smul, one_smul]
    | one => simp
    | mul σ τ _ _ hσ hτ =>
      intro w
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ, smul_smul, map_mul, mul_comm]
  have h := hperm (Equiv.swap i j) v
  rw [Equiv.comp_swap_eq_update, hv, Function.update_eq_self, ← hv, Function.update_eq_self,
    Equiv.Perm.sign_swap hij, Units.neg_smul, one_smul] at h
  -- Since `f v = -f v` and `2` is invertible, `f v = 0`.
  have h2 : (2 : R) • f v = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  rw [← invOf_smul_smul (2 : R) (f v), h2, smul_zero]

end TauCeti
