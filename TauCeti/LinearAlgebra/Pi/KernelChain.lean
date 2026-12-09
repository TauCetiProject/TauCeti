/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite chains of linear kernels

A kernel between two finite sets assigns a linear map to each pair of labels. It acts on a
family of vectors by summing over the incoming labels. The action of a chain of kernels can
be expanded as a sum over paths, composing only the maps on each path. The label sets and the
coefficient modules may vary from stage to stage.

For class-sum theta lifts, the labels are the double cosets at each stage. The expansion
keeps the maps attached to a whole path together, so bounds on a composite can be applied
before summing. The class-sum formula is the finite algebraic step of
`New.Data.chainCombination_eq_sum` in [lsernau/grh-lean at `72fead1`][short-proof]. The
formalization is adapted from [TauCeti#50476](https://github.com/TauCetiProject/TauCeti/pull/50476)
by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean
-/

public section

open scoped BigOperators

namespace TauCeti

variable {R : Type*} [Semiring R]
variable {C V : ℕ → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]

/-- The contribution of a single path to a kernel chain. The path `c` specifies the labels
before the last stage; `b` specifies the terminal label. The empty path is evaluation. -/
def kernelPath (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)) :
    (n : ℕ) → ((i : Fin n) → C i) → C n → (C 0 → V 0) →ₗ[R] V n
  | 0, _, b => LinearMap.proj b
  | n + 1, c, b => (K n b (c (Fin.last n))).comp (kernelPath K n (Fin.init c) (c (Fin.last n)))

/-- An empty path acts by evaluation at its terminal label. -/
@[simp]
theorem kernelPath_zero (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1))
    (c : (i : Fin 0) → C i) (b : C 0) : kernelPath K 0 c b = LinearMap.proj b := (rfl)

/-- A nonempty path acts by composing its prefix with its last kernel block. -/
@[simp]
theorem kernelPath_succ (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)) {n : ℕ}
    (c : (i : Fin (n + 1)) → C i) (b : C (n + 1)) :
    kernelPath K (n + 1) c b =
      (K n b (c (Fin.last n))).comp (kernelPath K n (Fin.init c) (c (Fin.last n))) := (rfl)

/-- A change of coordinates at each label passes through a path composite when the
individual kernel blocks intertwine the coordinate maps. -/
theorem kernelPath_intertwine {W : ℕ → Type*} [∀ j, AddCommMonoid (W j)] [∀ j, Module R (W j)]
    {K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)}
    {L : ∀ j, C (j + 1) → C j → W j →ₗ[R] W (j + 1)}
    (e : ∀ j, C j → V j → W j)
    (he : ∀ j b a v, L j b a (e j a v) = e (j + 1) b (K j b a v))
    (n : ℕ) (c : (i : Fin n) → C i) (v : C 0 → V 0) (b : C n) :
    kernelPath L n c b (fun a ↦ e 0 a (v a)) = e n b (kernelPath K n c b v) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [kernelPath_succ, LinearMap.comp_apply, ih, he]

variable [∀ j, Fintype (C j)]

/-- Compose the class-sum operators up to stage `n`, in the order of the chain. -/
noncomputable def kernelChain (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)) :
    (n : ℕ) → (C 0 → V 0) →ₗ[R] (C n → V n)
  | 0 => LinearMap.id
  | n + 1 => by
    classical
    exact (LinearMap.pi fun b ↦ LinearMap.lsum R (fun _ : C n ↦ V n) ℕ (K n b)).comp
      (kernelChain K n)

/-- The empty kernel chain is the identity operator. -/
@[simp]
theorem kernelChain_zero (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)) :
    kernelChain K 0 = LinearMap.id := (rfl)

/-- A final kernel sum acts on the result of the preceding chain. -/
@[simp]
theorem kernelChain_succ_apply (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)) (n : ℕ)
    (v : C 0 → V 0) (b : C (n + 1)) :
    kernelChain K (n + 1) v b = ∑ a, K n b a (kernelChain K n v a) := by
  classical
  simp [kernelChain, LinearMap.sum_apply]

/-- Evaluating a chain of finite kernel sums is a single sum over tuples of earlier labels.
There is no choice of basis in the coefficient modules. -/
theorem kernelChain_apply_eq_sum (K : ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1))
    (n : ℕ) (v : C 0 → V 0) (b : C n) :
    kernelChain K n v b = ∑ c : (i : Fin n) → C i, kernelPath K n c b v := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [kernelChain_succ_apply, ih, map_sum]
    let e := Fin.snocEquiv (fun i : Fin (n + 1) ↦ C i)
    rw [← e.sum_comp (fun c ↦ kernelPath K (n + 1) c b v), Fintype.sum_prod_type]
    simp [e, Fin.snocEquiv_apply]

/-- A weighted combination of kernel chains is the sum over paths of the weighted
composites on each path. Thus the sum over chain data can be taken separately on each
path, for instance when only the combined data have a covariance property. -/
theorem sum_smul_kernelChain_apply_eq_sum {I : Type*} (s : Finset I) (w : I → R)
    (K : I → ∀ j, C (j + 1) → C j → V j →ₗ[R] V (j + 1)) (n : ℕ)
    (v : C 0 → V 0) (b : C n) :
    (∑ i ∈ s, w i • kernelChain (K i) n v b) =
      ∑ c : (j : Fin n) → C j, ∑ i ∈ s, w i • kernelPath (K i) n c b v := by
  simp only [kernelChain_apply_eq_sum, Finset.smul_sum]
  exact Finset.sum_comm

end TauCeti
