/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Coefficient functions, hierarchical and remainder sets of the Itô–Taylor expansion

Consider a scalar Itô equation `dX = a(t, X) dt + ∑ⱼ bⱼ(t, X) dWʲ` driven by `m` Brownian
motions. Multi-indices are lists `α : List (Fin (m + 1))`, where the component `0` stands for
integration in time and `j.succ` for integration against `Wʲ`. The Itô–Taylor expansion of a
function `f(t, X t)` is built from two operators,

* `L⁰ g = ∂ₜ g + a ∂ₓ g + ½ (∑ⱼ bⱼ²) ∂ₓ² g`, the generator, and
* `Lʲ g = bⱼ ∂ₓ g`,

through the coefficient functions `f_v = f` and `f_{k :: α} = Lᵏ f_α`, and it is truncated along
a hierarchical set of multi-indices, with the remainder indexed by the remainder set.

All derivatives are Mathlib's `deriv` and `iteratedDeriv`, which take the junk value `0` where
the function is not differentiable; the operators are meant for smooth coefficients.

## Main definitions

* `TauCeti.generatorOp a b g`: the operator `L⁰`.
* `TauCeti.diffusionOp bj g`: the operator `Lʲ` for the diffusion coefficient `bj`.
* `TauCeti.itoOperator a b k g`: `Lᵏ` for a component `k : Fin (m + 1)`.
* `TauCeti.itoCoefficient a b f α`: the coefficient function `f_α`.
* `TauCeti.IsHierarchicalSet A`: a finite set of multi-indices (over any alphabet) is nonempty
  and closed under deleting the first component.
* `TauCeti.remainderSet A`: the multi-indices outside `A` whose tail lies in `A`.
* `TauCeti.milsteinSet m`: the set `{v} ∪ {(k)} ∪ {(j₁, j₂) | j₁, j₂ ≥ 1}` of the Milstein
  scheme.

## Main results

* `TauCeti.itoCoefficient_id_singleton_zero`, `TauCeti.itoCoefficient_id_singleton_succ`,
  `TauCeti.itoCoefficient_id_pair_succ`: for `f(t, x) = x`, `f₍₀₎ = a`, `f₍ⱼ₎ = bⱼ` and
  `f₍ⱼ₁,ⱼ₂₎ = bⱼ₁ ∂ₓ bⱼ₂`.
* `TauCeti.itoCoefficient_id_zero_succ`, `TauCeti.itoCoefficient_id_succ_zero`: for
  `f(t, x) = x`, `f₍₀,ⱼ₎ = L⁰ bⱼ` and `f₍ⱼ,₀₎ = Lʲ a`.
* `TauCeti.generatorOp_sq`: `L⁰ x² = 2 a x + ∑ⱼ bⱼ²`.
* `TauCeti.IsHierarchicalSet.nil_mem`: a hierarchical set contains the empty multi-index.
* `TauCeti.mem_remainderSet`: `β ∈ B(A)` iff `β` is nonempty, `β ∉ A` and the tail of `β`
  lies in `A`.
* `TauCeti.isHierarchicalSet_milsteinSet`: the Milstein set is hierarchical.
* `TauCeti.remainderSet_euler_one`, `TauCeti.remainderSet_milsteinSet_one`: for one Brownian
  motion, the remainder set of `{v, (0), (1)}` is `{(0,0), (0,1), (1,0), (1,1)}`, and the
  remainder set of the Milstein set `{v, (0), (1), (1,1)}` is
  `{(0,0), (1,0), (0,1), (0,1,1), (1,1,1)}`.

## References

* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §5.3, (3.1)–(3.3), p. 177, and §5.4, (4.1)–(4.4), pp. 180–181.
-/

public section

noncomputable section

namespace TauCeti

/-! ### The operators `L⁰`, `Lʲ` and the coefficient functions -/

section Operators

variable {m : ℕ}

/-- The generator `L⁰ g = ∂ₜ g + a ∂ₓ g + ½ (∑ⱼ bⱼ²) ∂ₓ² g` of the scalar equation
`dX = a(t, X) dt + ∑ⱼ bⱼ(t, X) dWʲ` driven by `m` Brownian motions, applied to `g(t, x)`. -/
def generatorOp (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => deriv (fun s => g s x) t + a t x * deriv (g t) x +
    2⁻¹ * (∑ j, b j t x ^ 2) * iteratedDeriv 2 (g t) x

/-- The defining formula of `TauCeti.generatorOp`. -/
theorem generatorOp_apply (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    generatorOp a b g t x = deriv (fun s => g s x) t + a t x * deriv (g t) x +
      2⁻¹ * (∑ j, b j t x ^ 2) * iteratedDeriv 2 (g t) x :=
  (rfl)

/-- The operator `Lʲ g = bⱼ ∂ₓ g` for the diffusion coefficient `bj`. -/
def diffusionOp (bj : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => bj t x * deriv (g t) x

/-- The defining formula of `TauCeti.diffusionOp`. -/
theorem diffusionOp_apply (bj g : ℝ → ℝ → ℝ) (t x : ℝ) :
    diffusionOp bj g t x = bj t x * deriv (g t) x :=
  (rfl)

/-- The operator `Lᵏ` for a multi-index component `k : Fin (m + 1)`: `L⁰` for `k = 0` and `Lʲ`
for `k = j.succ`. -/
def itoOperator (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (k : Fin (m + 1))
    (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  Fin.cases (generatorOp a b g) (fun j => diffusionOp (b j) g) k

/-- The operator of the time component is the generator: `L⁰ = generatorOp a b`. -/
@[simp]
theorem itoOperator_zero (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    itoOperator a b 0 g = generatorOp a b g :=
  (rfl)

/-- The operator of the noise component `j.succ` is `Lʲ = diffusionOp (b j)`. -/
@[simp]
theorem itoOperator_succ (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (j : Fin m)
    (g : ℝ → ℝ → ℝ) : itoOperator a b j.succ g = diffusionOp (b j) g :=
  (rfl)

/-- The Itô coefficient functions of `f` along a multi-index: `f_v = f` and
`f_{k :: α} = Lᵏ f_α`, so that the first component of the multi-index is the operator applied
last. -/
def itoCoefficient (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    List (Fin (m + 1)) → ℝ → ℝ → ℝ
  | [] => f
  | k :: α => itoOperator a b k (itoCoefficient a b f α)

/-- The coefficient function of the empty multi-index is the function itself. -/
@[simp]
theorem itoCoefficient_nil (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    itoCoefficient a b f [] = f :=
  (rfl)

/-- The coefficient function of `k :: α` is `Lᵏ` applied to that of `α`. -/
@[simp]
theorem itoCoefficient_cons (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (k : Fin (m + 1)) (α : List (Fin (m + 1))) :
    itoCoefficient a b f (k :: α) = itoOperator a b k (itoCoefficient a b f α) :=
  (rfl)

variable (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ)

/-- For `f(t, x) = x`, the coefficient function of the time index is the drift: `f₍₀₎ = a`. -/
theorem itoCoefficient_id_singleton_zero :
    itoCoefficient a b (fun _ x => x) [0] = a := by
  ext t x
  simp [generatorOp_apply, iteratedDeriv_succ]

/-- For `f(t, x) = x`, the coefficient function of the noise index `j.succ` is the diffusion
coefficient: `f₍ⱼ₎ = bⱼ`. -/
theorem itoCoefficient_id_singleton_succ (j : Fin m) :
    itoCoefficient a b (fun _ x => x) [j.succ] = b j := by
  ext t x
  simp [diffusionOp_apply]

/-- For `f(t, x) = x`, the coefficient function of two noise indices is
`f₍ⱼ₁,ⱼ₂₎ = bⱼ₁ ∂ₓ bⱼ₂`. -/
theorem itoCoefficient_id_pair_succ (j₁ j₂ : Fin m) :
    itoCoefficient a b (fun _ x => x) [j₁.succ, j₂.succ] =
      fun t x => b j₁ t x * deriv (b j₂ t) x := by
  rw [itoCoefficient_cons, itoCoefficient_id_singleton_succ, itoOperator_succ]
  ext t x
  exact diffusionOp_apply _ _ t x

/-- For `f(t, x) = x`, the coefficient function of the multi-index `(0, j)` is `L⁰ bⱼ`: the
generator is applied last. -/
theorem itoCoefficient_id_zero_succ (j : Fin m) :
    itoCoefficient a b (fun _ x => x) [0, j.succ] = generatorOp a b (b j) := by
  rw [itoCoefficient_cons, itoCoefficient_id_singleton_succ, itoOperator_zero]

/-- For `f(t, x) = x`, the coefficient function of the multi-index `(j, 0)` is `Lʲ a`. -/
theorem itoCoefficient_id_succ_zero (j : Fin m) :
    itoCoefficient a b (fun _ x => x) [j.succ, 0] = diffusionOp (b j) a := by
  rw [itoCoefficient_cons, itoCoefficient_id_singleton_zero, itoOperator_succ]

/-- The generator applied to `f(t, x) = x²` is `L⁰ x² = 2 a x + ∑ⱼ bⱼ²`. -/
theorem generatorOp_sq (t x : ℝ) :
    generatorOp a b (fun _ y => y ^ 2) t x = 2 * a t x * x + ∑ j, b j t x ^ 2 := by
  rw [generatorOp_apply, deriv_const, deriv_pow_field, iteratedDeriv_pow,
    Nat.descFactorial_self, Nat.factorial_two]
  push_cast
  ring

end Operators

/-! ### Hierarchical and remainder sets -/

section Sets

variable {ι : Type*}

/-- A set of multi-indices over the alphabet `ι` is hierarchical if it is nonempty and closed
under deleting the first component. Being finite, it has bounded length. -/
def IsHierarchicalSet (A : Finset (List ι)) : Prop :=
  A.Nonempty ∧ ∀ α ∈ A, α ≠ [] → α.tail ∈ A

/-- The defining property of `TauCeti.IsHierarchicalSet`. -/
theorem isHierarchicalSet_iff {A : Finset (List ι)} :
    IsHierarchicalSet A ↔ A.Nonempty ∧ ∀ α ∈ A, α ≠ [] → α.tail ∈ A :=
  Iff.rfl

/-- A hierarchical set contains the empty multi-index `v`. -/
theorem IsHierarchicalSet.nil_mem {A : Finset (List ι)} (hA : IsHierarchicalSet A) : [] ∈ A := by
  obtain ⟨⟨α, hα⟩, h⟩ := hA
  induction α with
  | nil => exact hα
  | cons k α ih => exact ih (h _ hα (List.cons_ne_nil k α))

variable [Fintype ι] [DecidableEq ι]

/-- The remainder set `B(A) = {α ∉ A | -α ∈ A}` of a set of multi-indices, where `-α` deletes
the first component: the multi-indices `k :: α` with `α ∈ A` and `k :: α ∉ A`. -/
def remainderSet (A : Finset (List ι)) : Finset (List ι) :=
  ((A ×ˢ (Finset.univ : Finset ι)).image fun p => p.2 :: p.1).filter (· ∉ A)

/-- A multi-index lies in the remainder set of `A` if and only if it is nonempty, lies outside
`A`, and its tail lies in `A`. -/
theorem mem_remainderSet {A : Finset (List ι)} {β : List ι} :
    β ∈ remainderSet A ↔ β ≠ [] ∧ β ∉ A ∧ β.tail ∈ A := by
  cases β with
  | nil => simp [remainderSet]
  | cons k β => simp [remainderSet, and_comm]

/-- A nonempty multi-index `k :: α` lies in the remainder set of `A` if and only if it lies
outside `A` and `α` lies in `A`. -/
theorem cons_mem_remainderSet {A : Finset (List ι)} {k : ι} {α : List ι} :
    k :: α ∈ remainderSet A ↔ k :: α ∉ A ∧ α ∈ A := by
  simp [mem_remainderSet]

/-- A set of multi-indices and its remainder set are disjoint. -/
theorem disjoint_remainderSet (A : Finset (List ι)) : Disjoint A (remainderSet A) :=
  Finset.disjoint_right.2 fun _ h => (mem_remainderSet.1 h).2.1

end Sets

/-! ### The Milstein set -/

section Milstein

/-- The hierarchical set `{v} ∪ {(k)} ∪ {(j₁, j₂) | j₁, j₂ ≥ 1}` of the Milstein scheme for `m`
Brownian motions. -/
def milsteinSet (m : ℕ) : Finset (List (Fin (m + 1))) :=
  {[]} ∪ (Finset.univ.image fun k : Fin (m + 1) => [k]) ∪
    (Finset.univ.image fun p : Fin m × Fin m => [p.1.succ, p.2.succ])

/-- The members of the Milstein set: the empty multi-index, the multi-indices of length one, and
the pairs of noise components. -/
theorem mem_milsteinSet {m : ℕ} {α : List (Fin (m + 1))} :
    α ∈ milsteinSet m ↔
      α = [] ∨ (∃ k, α = [k]) ∨ ∃ j₁ j₂ : Fin m, α = [j₁.succ, j₂.succ] := by
  simp [milsteinSet, eq_comm (b := α)]

/-- The Milstein set is hierarchical. -/
theorem isHierarchicalSet_milsteinSet (m : ℕ) : IsHierarchicalSet (milsteinSet m) := by
  refine ⟨⟨[], mem_milsteinSet.2 (Or.inl rfl)⟩, fun α hα hne => ?_⟩
  rcases mem_milsteinSet.1 hα with rfl | ⟨k, rfl⟩ | ⟨j₁, j₂, rfl⟩
  · exact absurd rfl hne
  · exact mem_milsteinSet.2 (Or.inl rfl)
  · exact mem_milsteinSet.2 (Or.inr (Or.inl ⟨j₂.succ, rfl⟩))

/-- For one Brownian motion, the remainder set of the Euler–Maruyama set `{v, (0), (1)}` is
`{(0,0), (0,1), (1,0), (1,1)}`. -/
theorem remainderSet_euler_one :
    remainderSet ({[], [0], [1]} : Finset (List (Fin 2))) =
      {[0, 0], [0, 1], [1, 0], [1, 1]} := by
  decide

/-- For one Brownian motion, the Milstein set is `{v, (0), (1), (1,1)}`. -/
theorem milsteinSet_one : milsteinSet 1 = {[], [0], [1], [1, 1]} := by
  decide

/-- For one Brownian motion, the remainder set of the Milstein set is
`{(0,0), (1,0), (0,1), (0,1,1), (1,1,1)}`. -/
theorem remainderSet_milsteinSet_one :
    remainderSet (milsteinSet 1) = {[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]} := by
  decide

end Milstein

end TauCeti
