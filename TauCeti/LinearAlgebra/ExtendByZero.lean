/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Logic.Function.Extend

/-!
# Linear extension of coordinate functions by zero

Mathlib's `Function.ExtendByZero.linearMap` along an injective index map `e` evaluates at `e i`
to the `i`-th coordinate. Along `Fin.castSucc` it views `M^N` as the coordinate hyperplane of
`M^(N + 1)` with vanishing last coordinate, `v ↦ Fin.snoc v 0`; `Fin.init` inverts it, and it
commutes with forgetting the first coordinate, `Fin.tail`.
Along any injective index map `e`, restriction `LinearMap.funLeft` along `e` inverts the
extension by zero, giving a linear equivalence with the submodule of functions vanishing outside
the range of `e`.
Along `Fin.succ` it is the coordinate shift `e_i ↦ e_(i + 1)`, which together with the first
basis vector `e₀ = Pi.single 0 1` splits `R^(N + 1)`: every vector is its first coordinate times
`e₀` plus the shift of its tail. Along the inclusion `Subtype.val` of a subtype, the extension
takes the value of the coordinate on the subtype and vanishes off it
(`Function.ExtendByZero.linearMap_val_apply`); the extension of the restriction of a function `v`
to a set `s` agrees with `v` on `s`, and for a finset `s` a sum over the coordinates of an
extension by zero reduces to a sum over `s`.
-/

public section

namespace Function.ExtendByZero

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Extension by zero along an injective index map evaluates at `e i` to the `i`-th
coordinate. -/
theorem linearMap_apply_of_injective {ι κ : Type*} {e : ι → κ} (he : Injective e)
    (v : ι → M) (i : ι) : linearMap R M e v (e i) = v i :=
  he.extend_apply v 0 i

/-- Extension by zero along an injective index map is injective. -/
theorem linearMap_injective {ι κ : Type*} {e : ι → κ} (he : Injective e) :
    Injective (linearMap R M e) :=
  extend_injective he (0 : κ → M)

/-- Restricting along an injective index map undoes the extension by zero. -/
@[simp]
theorem funLeft_linearMap {ι κ : Type*} {e : ι → κ} (he : Injective e) (v : ι → M) :
    LinearMap.funLeft R M e (linearMap R M e v) = v :=
  Function.extend_comp he v 0

/-- Extension by zero vanishes outside the range of the index map. -/
theorem linearMap_apply_of_notMem_range {ι κ : Type*} {e : ι → κ} (v : ι → M)
    {j : κ} (hj : j ∉ Set.range e) : linearMap R M e v j = 0 :=
  Function.extend_apply' v (0 : κ → M) j hj

/-- The range of extension by zero consists of functions vanishing outside the index map's range. -/
theorem mem_range_linearMap_iff {ι κ : Type*} {e : ι → κ} {v : κ → M} :
    v ∈ LinearMap.range (linearMap R M e) ↔ ∀ j ∉ Set.range e, v j = 0 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩ j hj
    exact linearMap_apply_of_notMem_range R w hj
  · intro hv
    refine ⟨v ∘ e, funext fun j ↦ ?_⟩
    rw [linearMap_apply]
    exact congrFun (Function.extend_comp_eq_of_forall_notMem_range hv) j

/-- Applying a linear map to a coefficient commutes with extension by zero. -/
theorem apply_linearMap {ι κ N : Type*} [AddCommMonoid N] [Module R N] {e : ι → κ}
    (g : M →ₗ[R] N) (v : ι → M) (j : κ) :
    g (linearMap R M e v j) = linearMap R N e (g ∘ v) j := by
  simpa only [linearMap_apply, Function.comp_def, Pi.zero_def, map_zero] using
    Function.apply_extend (g := v) g e (0 : κ → M) j

/-- Extension by zero along an injective index map is a linear equivalence onto its range,
with restriction along the index map as its inverse. -/
noncomputable def linearEquivRange {ι κ : Type*} {e : ι → κ} (he : Injective e) :
    (ι → M) ≃ₗ[R] LinearMap.range (linearMap R M e) :=
  LinearEquiv.ofLeftInverse (f := linearMap R M e) (g := LinearMap.funLeft R M e)
    (funLeft_linearMap R he)

/-- The forward equivalence extends by zero. -/
@[simp] theorem linearEquivRange_apply {ι κ : Type*} {e : ι → κ} (he : Injective e) (v : ι → M) :
    (linearEquivRange R he v).val = linearMap R M e v :=
  LinearEquiv.ofLeftInverse_apply (funLeft_linearMap R he) v

/-- The inverse equivalence evaluates at the image of the index under the index map. -/
@[simp] theorem linearEquivRange_symm_apply {ι κ : Type*} {e : ι → κ} (he : Injective e)
    (v : LinearMap.range (linearMap R M e)) (i : ι) :
    (linearEquivRange R he).symm v i = v.val (e i) := by
  rw [linearEquivRange, LinearEquiv.ofLeftInverse_symm_apply, LinearMap.funLeft_apply]

/-- Extension by zero from a set `s` of the restriction of `v` to `s` agrees with `v` on `s`. -/
theorem linearMap_val_apply_of_domRestrict_eq {α : Type*} {s : Set α} {g : s → M} {v : α → M}
    (hv : s.domRestrict v = g) {a : α} (ha : a ∈ s) : linearMap R M Subtype.val g a = v a := by
  rw [linearMap_apply, Function.extend_val_apply ha, ← hv, Set.domRestrict_apply]

/-- Extension by zero along the inclusion of a subtype takes the value of the coordinate on the
subtype, and vanishes off it. -/
theorem linearMap_val_apply {α : Type*} {p : α → Prop} [DecidablePred p] (v : Subtype p → M)
    (a : α) : linearMap R M Subtype.val v a = if h : p a then v ⟨a, h⟩ else 0 := by
  split_ifs with h
  · exact linearMap_apply_of_injective R Subtype.val_injective v ⟨a, h⟩
  · exact linearMap_apply_of_notMem_range R v (by simpa using h)

/-- Extension by zero along an injective index map sends the basis vector at `i` to the basis
vector at `e i`. -/
theorem linearMap_single {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {e : ι → κ}
    (he : Injective e) (i : ι) (a : M) : linearMap R M e (Pi.single i a) = Pi.single (e i) a :=
  he.extend_single i a

/-- Along the inclusion of a finset `s`, a sum over all coordinates of an extension by zero
reduces to a sum over `s`, when the summands vanish at the coordinate `0`. -/
theorem sum_linearMap_val_apply {ι N : Type*} [Fintype ι] [AddCommMonoid N] {s : Finset ι}
    {F : ι → M → N} (hF : ∀ i, F i 0 = 0) (v : s → M) :
    ∑ i, F i (linearMap R M ((↑) : s → ι) v i) = ∑ i : s, F i (v i) := by
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
      rw [linearMap_apply_of_notMem_range R v (by simpa using hi), hF], ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [linearMap_apply_of_injective R Subtype.val_injective]

/-- Extension by zero along `e' ∘ e` is the composite of the extensions, provided the outer map
`e'` is injective; the inner map `e` may be arbitrary. -/
theorem linearMap_comp {ι κ η : Type*} {e : ι → κ} {e' : κ → η} (he' : Injective e') :
    linearMap R M (e' ∘ e) = linearMap R M e' ∘ₗ linearMap R M e := by
  ext v : 1
  exact he'.extend_comp_extend v 0

/-- Extension by zero along the identity is the identity. -/
@[simp]
theorem linearMap_id {ι : Type*} : linearMap R M (id : ι → ι) = LinearMap.id := by
  ext v : 1
  exact extend_id v 0

variable {N : ℕ}

/-- Taking the initial segment undoes the extension by zero along `Fin.castSucc`. -/
@[simp]
theorem init_linearMap_castSucc (v : Fin N → M) :
    Fin.init (linearMap R M Fin.castSucc v) = v := by
  funext i
  rw [Fin.init, linearMap_apply_of_injective R (Fin.castSucc_injective N)]

/-- The extension by zero along `Fin.castSucc` vanishes at the last coordinate. -/
theorem linearMap_castSucc_last (v : Fin N → M) :
    linearMap R M Fin.castSucc v (Fin.last N) = 0 := by
  simp

/-- The extension by zero along `Fin.castSucc` appends a zero last coordinate. -/
theorem linearMap_castSucc_apply (v : Fin N → M) :
    linearMap R M Fin.castSucc v = Fin.snoc v 0 := by
  rw [← Fin.snoc_init_self (linearMap R M Fin.castSucc v), init_linearMap_castSucc,
    linearMap_castSucc_last]

/-- Forgetting the first coordinate commutes with the extension by zero along `Fin.castSucc`,
which appends a zero last coordinate. -/
theorem tail_linearMap_castSucc (v : Fin (N + 1) → M) :
    Fin.tail (linearMap R M Fin.castSucc v) = linearMap R M Fin.castSucc (Fin.tail v) := by
  rw [linearMap_castSucc_apply, linearMap_castSucc_apply]
  funext i
  induction i using Fin.lastCases <;> simp [Fin.tail, Fin.succ_castSucc, -Fin.castSucc_succ]

variable {R} in
/-- Every vector of `R^(N + 1)` is its first coordinate times `e₀` plus the shift of its tail. -/
theorem eq_smul_single_zero_add_linearMap_succ_tail (w : Fin (N + 1) → R) :
    w = w 0 • Pi.single 0 1 + linearMap R R Fin.succ (Fin.tail w) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Pi.add_apply, linearMap_apply_of_injective R (Fin.succ_injective N)]
    simp [Fin.tail]

/-- The basis matrix for extension by zero along an embedding consists of the
corresponding columns of the identity. -/
public theorem toMatrix_linearMap {ι κ S : Type*} [CommSemiring S]
    [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (Function.ExtendByZero.linearMap S S e) =
      (1 : Matrix κ κ S).submatrix id e := by
  ext q p
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Function.ExtendByZero.linearMap_single S e.injective]
  simp [Pi.single_apply, Matrix.one_apply]

end Function.ExtendByZero
