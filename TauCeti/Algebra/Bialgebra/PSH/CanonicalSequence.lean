/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.Adjoint
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# The canonical sequences of a PSH-algebra

Let `ρ` be a primitive basis element of a PSH-algebra `H`. Zelevinsky attaches to `ρ` two sequences
`x₀ = 1, x₁ = ρ, x₂, …` and `y₀ = 1, y₁ = ρ, y₂, …` of basis elements with `ρ* xₙ₊₁ = xₙ` and
`ρ* yₙ₊₁ = yₙ`. For the ring of symmetric functions with its Schur basis they are the complete
homogeneous and the elementary symmetric functions. The relations proved here are what an
identification of an abstract PSH-algebra with a single primitive basis element with that ring
builds on. That the `xₙ` with `n ≥ 1` are algebraically independent and generate `H` is proved in
`TauCeti.Algebra.Bialgebra.PSH.PolynomialGenerators`.

We call a sequence of basis elements with these properties a *canonical sequence* over `ρ`, and
show that there are exactly two of them. The recursion rests on the fact that a product `ρ * β` has
norm two when `ρ* β` is a basis element, so that it is a sum of two distinct basis elements; if
moreover `ρ* ρ* β` is a basis element, then `ρ*` lowers exactly one of the two summands to `β`. For
two different canonical sequences `x` and `y` we then prove that

* `ρ² = x₂ + y₂`, and `xₙ ≠ yₙ` for `n ≥ 2`;
* the terms of `x` are the basis elements killed by `y₂*` and by `σ*` for all primitive basis
  elements `σ ≠ ρ`;
* `xₘ* xₘ₊ₙ = xₙ`, and `yₘ* xₙ = 0` for `m ≥ 2`;
* `Δ xₙ = ∑ᵢ₊ⱼ₌ₙ xᵢ ⊗ xⱼ`;
* `∑ₖ (-1)ᵏ xₖ yₙ₋ₖ = 0` for `n ≥ 1`.

The literature states these facts for a PSH-algebra in which `ρ` is the only primitive basis
element, and with `deg ρ = 1`. Neither assumption is needed: over any primitive basis element the
canonical sequences exist, and their `n`-th terms have degree `n * deg ρ`.

The relation `xₘ* xₘ₊ₙ = xₙ` holds for a canonical sequence `x` over any basis element `ρ`,
primitive or not, and `yₘ* xₙ = 0` holds whenever `xₘ ≠ yₘ` for a second canonical sequence `y` over
`ρ`. Both follow from positivity: `ρᵐ` is the sum of `xₘ` and an element `r` with nonnegative
coordinates, and `xₙ = (ρᵐ)* xₘ₊ₙ = xₘ* xₘ₊ₙ + r* xₘ₊ₙ` is a basis element, so that the second
summand vanishes.

## Main declarations

* `TauCeti.PSHAlgebra.IsCanonicalSequence`: the canonical sequences over a basis element.
* `TauCeti.PSHAlgebra.existsUnique_adjoint_basis_eq`: the step of the recursion.
* `TauCeti.PSHAlgebra.exists_isCanonicalSequence_pair`: there are exactly two canonical sequences
  over a primitive basis element.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.adjoint_apply_add`,
  `TauCeti.PSHAlgebra.IsCanonicalSequence.adjoint_apply_eq_zero_of_ne`: the operators `xₘ*` and
  `yₘ*` on the terms of `x`.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.exists_eq_iff`: the characterization of the terms of a
  canonical sequence.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.comul_basis_apply`: the comultiplication of a canonical
  sequence.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.sum_antidiagonal_neg_one_pow_smul_mul_eq_zero`: the
  alternating relation.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, §3.3, in particular
  Theorems 3.3.1 and 3.3.3.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-! ### Basis elements lowered to basis elements -/

section Step

variable {P} {ρ : Ω}

/-- If `p* α` is the basis element `β`, then `α` occurs in `p * β` with coefficient one. -/
private theorem repr_mul_basis_of_adjoint_eq {p : H} {α β : Ω}
    (h : P.adjoint p (P.basis α) = P.basis β) : P.basis.repr (p * P.basis β) α = 1 := by
  rw [← inner_basis_left, ← repr_adjoint, h, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- If `ρ` is primitive and `ρ* β` is a basis element, then `ρ * β` is the sum of two distinct
basis elements. -/
private theorem exists_basis_mul_basis_eq_add (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    {β γ : Ω} (h : P.adjoint (P.basis ρ) (P.basis β) = P.basis γ) :
    ∃ α α', α ≠ α' ∧ P.basis ρ * P.basis β = P.basis α + P.basis α' := by
  classical
  refine (P.basis.toDual_self_eq_two_iff_of_nonneg (P.mul_repr_nonneg ρ β)).1 ?_
  -- `⟪ρ * β, ρ * β⟫ = ⟪ρ* (ρ * β), β⟫ = ⟪ρ * γ + β, β⟫ = ⟪γ, ρ* β⟫ + 1`.
  rw [Module.Basis.toDual_apply_eq_finsuppSum, ← inner_apply, ← inner_adjoint,
    P.adjoint_basis_basis_mul_self hρ, h, map_add, LinearMap.add_apply,
    ← inner_adjoint_right, h]
  simp

/-- If `ρ * β` is the sum of the basis elements `α` and `α'`, then every basis element that `ρ*`
lowers to `β` is `α` or `α'`. -/
private theorem eq_or_eq_of_adjoint_eq {α α' β ε : Ω}
    (hadd : P.basis ρ * P.basis β = P.basis α + P.basis α')
    (h : P.adjoint (P.basis ρ) (P.basis ε) = P.basis β) : ε = α ∨ ε = α' := by
  by_contra! hε
  have := repr_mul_basis_of_adjoint_eq h
  simp [hadd, Finsupp.single_eq_of_ne hε.1, Finsupp.single_eq_of_ne hε.2] at this

/-- If `ρ` is primitive, `ρ* α = β` and `ρ* β` is a basis element, then `ρ * β` is the sum of `α`
and another basis element. -/
private theorem exists_basis_mul_basis_eq_basis_add
    (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) {α β γ : Ω}
    (hα : P.adjoint (P.basis ρ) (P.basis α) = P.basis β)
    (hβ : P.adjoint (P.basis ρ) (P.basis β) = P.basis γ) :
    ∃ α', α ≠ α' ∧ P.basis ρ * P.basis β = P.basis α + P.basis α' := by
  obtain ⟨b, b', hne, hadd⟩ := exists_basis_mul_basis_eq_add hρ hβ
  rcases eq_or_eq_of_adjoint_eq hadd hα with rfl | rfl
  · exact ⟨b', hne, hadd⟩
  · exact ⟨b, hne.symm, hadd.trans (add_comm _ _)⟩

/-- The square of a primitive basis element `ρ` is the sum of two distinct basis elements, and `ρ*`
lowers both of them to `ρ`. -/
private theorem exists_basis_mul_self_eq_add (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) :
    ∃ α α', α ≠ α' ∧ P.basis ρ * P.basis ρ = P.basis α + P.basis α' ∧
      P.adjoint (P.basis ρ) (P.basis α) = P.basis ρ ∧
      P.adjoint (P.basis ρ) (P.basis α') = P.basis ρ := by
  have hρρ := P.adjoint_basis_basis_self hρ
  obtain ⟨α, α', hne, hadd⟩ := exists_basis_mul_basis_eq_add hρ (hρρ.trans P.basis_one.symm)
  have hsum : P.adjoint (P.basis ρ) (P.basis α) + P.adjoint (P.basis ρ) (P.basis α') =
      P.basis ρ + P.basis ρ := by
    rw [← map_add, ← hadd, P.adjoint_basis_basis_mul_self hρ, hρρ, mul_one]
  have hα : P.basis.repr (P.adjoint (P.basis ρ) (P.basis α)) ρ = 1 := by
    simp [repr_adjoint_basis, hadd, Finsupp.single_eq_of_ne hne]
  have key (γ : Ω) := congr(P.basis.repr $hsum γ)
  simp only [map_add, add_apply, Module.Basis.repr_self] at key
  refine ⟨α, α', hne, hadd, P.basis.ext_elem fun γ => ?_, P.basis.ext_elem fun γ => ?_⟩ <;>
  · have h1 := P.repr_adjoint_basis_nonneg ρ α γ
    have h2 := P.repr_adjoint_basis_nonneg ρ α' γ
    have h3 := key γ
    rw [Module.Basis.repr_self]
    rcases eq_or_ne γ ρ with rfl | hγ
    · simp only [Finsupp.single_eq_same] at h3 ⊢
      omega
    · simp only [Finsupp.single_eq_of_ne hγ] at h3 ⊢
      omega

/-- **The step of the recursion**: if `ρ` is primitive and `ρ* β`, `ρ* ρ* β` are basis elements,
then there is exactly one basis element `α` with `ρ* α = β`. -/
theorem existsUnique_adjoint_basis_eq (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) {β γ δ : Ω}
    (hβ : P.adjoint (P.basis ρ) (P.basis β) = P.basis γ)
    (hγ : P.adjoint (P.basis ρ) (P.basis γ) = P.basis δ) :
    ∃! α, P.adjoint (P.basis ρ) (P.basis α) = P.basis β := by
  -- Write `ρ * β = α + α'` and `ρ * γ = β + β'`. Then `ρ* α + ρ* α' = 2 β + β'`, where `β` has
  -- coefficient one in `ρ* α` and in `ρ* α'`, so `β'` occurs in exactly one of them.
  obtain ⟨β', hββ', hργ⟩ := exists_basis_mul_basis_eq_basis_add hρ hβ hγ
  obtain ⟨α, α', hne, hadd⟩ := exists_basis_mul_basis_eq_add hρ hβ
  have key (ε : Ω) := congr(P.basis.repr (P.adjoint (P.basis ρ) $hadd) ε)
  simp only [P.adjoint_basis_basis_mul_self hρ, hβ, hργ, map_add, add_apply,
    Module.Basis.repr_self] at key
  wlog h0 : P.basis.repr (P.adjoint (P.basis ρ) (P.basis α)) β' = 0 generalizing α α'
  · refine this α' α hne.symm (hadd.trans (add_comm _ _)) (fun ε => (key ε).trans (add_comm _ _)) ?_
    have h1 := P.repr_adjoint_basis_nonneg ρ α β'
    have h2 := P.repr_adjoint_basis_nonneg ρ α' β'
    have h3 := key β'
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hββ'.symm] at h3
    omega
  have hα : P.basis.repr (P.adjoint (P.basis ρ) (P.basis α)) β = 1 := by
    simp [repr_adjoint_basis, hadd, Finsupp.single_eq_of_ne hne]
  refine ⟨α, P.basis.ext_elem fun ε => ?_, fun ε hε => ?_⟩
  · rw [Module.Basis.repr_self]
    rcases eq_or_ne ε β with rfl | h
    · rw [hα, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h]
    rcases eq_or_ne ε β' with rfl | h'
    · exact h0
    have h1 := P.repr_adjoint_basis_nonneg ρ α ε
    have h2 := P.repr_adjoint_basis_nonneg ρ α' ε
    have h3 := key ε
    simp only [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h'] at h3
    omega
  · refine (eq_or_eq_of_adjoint_eq hadd hε).resolve_right ?_
    rintro rfl
    have h3 := key β'
    simp [h0, hε, Finsupp.single_eq_of_ne hββ'.symm] at h3

end Step

/-! ### Canonical sequences -/

/-- A *canonical sequence* over a basis element `ρ` is a sequence `x₀ = 1, x₁, x₂, …` of basis
elements with `ρ* xₙ₊₁ = xₙ`. For the symmetric functions, with `ρ = p₁`, the canonical sequences
are the complete homogeneous and the elementary symmetric functions. -/
structure IsCanonicalSequence (ρ : Ω) (x : ℕ → Ω) : Prop where
  /-- The sequence starts at `1`. -/
  apply_zero : x 0 = P.one
  /-- The operator `ρ*` lowers the index by one. -/
  adjoint_succ (n : ℕ) : P.adjoint (P.basis ρ) (P.basis (x (n + 1))) = P.basis (x n)

namespace IsCanonicalSequence

variable {P} {ρ : Ω} {x y z : ℕ → Ω}

/-- The term `x₁` of a canonical sequence `x` over `ρ` is `ρ`. -/
theorem apply_one (hx : P.IsCanonicalSequence ρ x) : x 1 = ρ := by
  have h := repr_mul_basis_of_adjoint_eq (hx.adjoint_succ 0)
  rw [hx.apply_zero, P.basis_one, mul_one, Module.Basis.repr_self, zero_add] at h
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at h
  exact zero_ne_one h

/-- The `n`-th term of a canonical sequence over `ρ` has degree `n * deg ρ`. -/
theorem deg_apply (hx : P.IsCanonicalSequence ρ x) (n : ℕ) : P.deg (x n) = n * P.deg ρ := by
  induction n with
  | zero => simp [hx.apply_zero]
  | succ n ih =>
    have h := repr_mul_basis_of_adjoint_eq (hx.adjoint_succ n)
    have hdeg := P.deg_eq_add_of_repr_mul_ne_zero (h.trans_ne one_ne_zero)
    rw [hdeg, ih, Nat.succ_mul, add_comm]

/-- If two canonical sequences `x` and `y` over a basis element of positive degree have terms `xₘ`
and `yₙ` of equal degree, then `m = n`. -/
theorem eq_of_deg_eq (hρ : 0 < P.deg ρ) (hx : P.IsCanonicalSequence ρ x)
    (hy : P.IsCanonicalSequence ρ y) {m n : ℕ} (h : P.deg (x m) = P.deg (y n)) : m = n :=
  Nat.eq_of_mul_eq_mul_right hρ (by rw [← hx.deg_apply, ← hy.deg_apply, h])

/-- The terms of a canonical sequence over a basis element of positive degree are distinct. -/
theorem injective (hρ : 0 < P.deg ρ) (hx : P.IsCanonicalSequence ρ x) :
    Function.Injective x := fun _ _ h =>
  hx.eq_of_deg_eq hρ hx (congrArg P.deg h)

/-- Two canonical sequences over `ρ` that agree at `n` agree at every index `m ≤ n`. -/
theorem apply_eq_of_le (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y)
    {m n : ℕ} (hmn : m ≤ n) (h : x n = y n) : x m = y m := by
  induction hmn using Nat.decreasingInduction with
  | self => exact h
  | of_succ k _ ih =>
    exact P.basis.injective (by rw [← hx.adjoint_succ, ih, hy.adjoint_succ])

/-- Two canonical sequences `x` and `y` over a primitive basis element are equal if `x₂ = y₂`. -/
theorem ext_of_apply_two (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (h : x 2 = y 2) :
    x = y := by
  have key (n : ℕ) : x (n + 2) = y (n + 2) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      refine (existsUnique_adjoint_basis_eq hρ (hx.adjoint_succ (n + 1))
        (hx.adjoint_succ n)).unique (hx.adjoint_succ (n + 2)) ?_
      rw [ih, hy.adjoint_succ]
  exact funext fun n => hx.apply_eq_of_le hy (Nat.le_add_right n 2) (key n)

/-- Two different canonical sequences over a primitive basis element differ at every index
`n ≥ 2`. -/
theorem apply_ne_apply (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) {n : ℕ}
    (hn : 2 ≤ n) : x n ≠ y n := fun h =>
  hxy (hx.ext_of_apply_two hρ hy (hx.apply_eq_of_le hy hn h))

/-- If `x` and `y` are two different canonical sequences over a primitive basis element `ρ`, then
`ρ² = x₂ + y₂`. -/
theorem basis_mul_self (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) :
    P.basis ρ * P.basis ρ = P.basis (x 2) + P.basis (y 2) := by
  obtain ⟨α, α', -, hadd, -⟩ := exists_basis_mul_self_eq_add hρ
  have hx2 := hx.apply_one ▸ hx.adjoint_succ 1
  have hy2 := hy.apply_one ▸ hy.adjoint_succ 1
  have hne := hx.apply_ne_apply hρ hy hxy le_rfl
  rcases eq_or_eq_of_adjoint_eq hadd hx2 with h | h <;>
    rcases eq_or_eq_of_adjoint_eq hadd hy2 with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · rw [hadd, h, h']
  · rw [hadd, h, h', add_comm]
  · exact absurd (h.trans h'.symm) hne

/-- If `x` and `y` are two different canonical sequences over a primitive basis element, then every
canonical sequence over it is equal to `x` or to `y`. -/
theorem eq_or_eq (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y)
    (hz : P.IsCanonicalSequence ρ z) : z = x ∨ z = y :=
  (eq_or_eq_of_adjoint_eq (hx.basis_mul_self hρ hy hxy)
    (hz.apply_one ▸ hz.adjoint_succ 1)).imp (hz.ext_of_apply_two hρ hx) (hz.ext_of_apply_two hρ hy)

end IsCanonicalSequence

/-- If `ρ` is a primitive basis element, then every basis element that `ρ*` lowers to `ρ` is the
term `x₂` of a canonical sequence `x` over `ρ`. -/
private theorem exists_isCanonicalSequence_apply_two {ρ α : Ω}
    (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hα : P.adjoint (P.basis ρ) (P.basis α) = P.basis ρ) :
    ∃ x, P.IsCanonicalSequence ρ x ∧ x 2 = α := by
  -- Iterate the recursion on pairs of consecutive terms, starting from `(ρ, α)`.
  let S := {p : Ω × Ω // P.adjoint (P.basis ρ) (P.basis p.2) = P.basis p.1 ∧
    ∃ γ, P.adjoint (P.basis ρ) (P.basis p.1) = P.basis γ}
  have hstep (p : S) : ∃ q : S, q.val.1 = p.val.2 := by
    obtain ⟨⟨β, β'⟩, h, γ, hγ⟩ := p
    obtain ⟨ε, hε, -⟩ := existsUnique_adjoint_basis_eq hρ h hγ
    exact ⟨⟨(β', ε), hε, β, h⟩, rfl⟩
  choose next hnext using hstep
  let p₀ : S := ⟨(ρ, α), hα, P.one, by rw [P.adjoint_basis_basis_self hρ, P.basis_one]⟩
  have hsucc (n : ℕ) : (next^[n + 1] p₀).val.1 = (next^[n] p₀).val.2 := by
    rw [Function.iterate_succ_apply', hnext]
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℕ → Ω, x 0 = P.one ∧ ∀ n, x (n + 1) = (next^[n] p₀).val.1 :=
    ⟨fun | 0 => P.one | n + 1 => (next^[n] p₀).val.1, rfl, fun _ => rfl⟩
  refine ⟨x, ⟨hx0, fun n => ?_⟩, by rw [hx 1, hsucc 0, Function.iterate_zero_apply]⟩
  cases n with
  | zero => rw [hx 0, Function.iterate_zero_apply, hx0, P.adjoint_basis_basis_self hρ, P.basis_one]
  | succ n => rw [hx (n + 1), hsucc n, hx n, (next^[n] p₀).property.1]

/-- **Existence and uniqueness of the canonical sequences** (Zelevinsky): over every primitive basis
element `ρ` there are exactly two canonical sequences. They differ at every index `n ≥ 2`
(`IsCanonicalSequence.apply_ne_apply`). -/
theorem exists_isCanonicalSequence_pair {ρ : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) :
    ∃ x y, x ≠ y ∧ P.IsCanonicalSequence ρ x ∧ P.IsCanonicalSequence ρ y ∧
      ∀ z, P.IsCanonicalSequence ρ z → z = x ∨ z = y := by
  obtain ⟨α, α', hne, -, hα, hα'⟩ := exists_basis_mul_self_eq_add hρ
  obtain ⟨x, hx, rfl⟩ := P.exists_isCanonicalSequence_apply_two hρ hα
  obtain ⟨y, hy, rfl⟩ := P.exists_isCanonicalSequence_apply_two hρ hα'
  have hxy : x ≠ y := fun h => hne (h ▸ rfl)
  exact ⟨x, y, hxy, hx, hy, fun z hz => hx.eq_or_eq hρ hy hxy hz⟩

/-- For every sequence `x` of basis elements there is a canonical sequence over the primitive basis
element `ρ` that differs from `x`. If `x` is itself canonical, this is the other one of the two
canonical sequences over `ρ`. -/
theorem exists_isCanonicalSequence_ne {ρ : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (x : ℕ → Ω) : ∃ y, P.IsCanonicalSequence ρ y ∧ x ≠ y := by
  obtain ⟨y, z, hyz, hy, hz, -⟩ := P.exists_isCanonicalSequence_pair hρ
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z, hz, hyz⟩
  · exact ⟨y, hy, h⟩

namespace IsCanonicalSequence

variable {P} {ρ : Ω} {x y : ℕ → Ω}

/-! ### The adjoint operators on a canonical sequence -/

/-- `(ρᵐ)* xₘ₊ₙ = xₙ` for a canonical sequence `x` over `ρ`. -/
theorem adjoint_pow_apply_add (hx : P.IsCanonicalSequence ρ x) (m n : ℕ) :
    P.adjoint (P.basis ρ ^ m) (P.basis (x (m + n))) = P.basis (x n) := by
  induction m with
  | zero => rw [pow_zero, adjoint_one, LinearMap.id_apply, zero_add]
  | succ m ih =>
    rw [pow_succ', adjoint_mul, LinearMap.comp_apply, add_right_comm, hx.adjoint_succ, ih]

/-- The term `xₘ` of a canonical sequence `x` over `ρ` occurs in `ρᵐ` with coefficient one. -/
theorem repr_pow_apply (hx : P.IsCanonicalSequence ρ x) (m : ℕ) :
    P.basis.repr (P.basis ρ ^ m) (x m) = 1 := by
  have h := repr_mul_basis_of_adjoint_eq (hx.adjoint_pow_apply_add m 0)
  rwa [add_zero, hx.apply_zero, P.basis_one, mul_one] at h

/-- For a canonical sequence `x` over `ρ`, the power `ρᵐ` is the sum of `xₘ` and an element with
nonnegative coordinates whose adjoint operator kills all terms of `x`. -/
private theorem exists_pow_eq_basis_add (hx : P.IsCanonicalSequence ρ x) (m : ℕ) :
    ∃ r, (∀ α, 0 ≤ P.basis.repr r α) ∧ P.basis ρ ^ m = P.basis (x m) + r ∧
      ∀ n, P.adjoint r (P.basis (x n)) = 0 := by
  obtain ⟨r, hr, hadd⟩ : ∃ r, (∀ α, 0 ≤ P.basis.repr r α) ∧
      P.basis ρ ^ m = P.basis (x m) + r := by
    refine ⟨P.basis.repr.symm ((P.basis.repr (P.basis ρ ^ m)).erase (x m)), fun α => ?_,
      P.basis.repr.injective ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      rcases eq_or_ne α (x m) with rfl | hα
      · exact Finsupp.erase_same.ge
      · rw [Finsupp.erase_ne hα]
        exact P.basis.repr_pow_nonneg P.mul_repr_nonneg
          (by rw [← P.basis_one]; exact P.basis.repr_self_nonneg P.one)
          (P.basis.repr_self_nonneg ρ) m α
    · simpa only [map_add, LinearEquiv.apply_symm_apply, Module.Basis.repr_self,
        hx.repr_pow_apply] using
        (Finsupp.single_add_erase (x m) (P.basis.repr (P.basis ρ ^ m))).symm
  refine ⟨r, hr, hadd, fun n => ?_⟩
  -- The basis element `xₙ = (ρᵐ)* xₘ₊ₙ` is the sum of `xₘ* xₘ₊ₙ` and `r* xₘ₊ₙ`, so one of them is
  -- zero. It is not the first, since `(ρⁿ)*` sends `xₘ* xₘ₊ₙ` to `xₘ* xₘ ≠ 0`.
  have hsum := hx.adjoint_pow_apply_add m n
  rw [hadd, map_add, LinearMap.add_apply] at hsum
  have hne : P.adjoint (P.basis (x m)) (P.basis (x (m + n))) ≠ 0 := fun h => by
    have h' := P.adjoint_adjoint_comm (P.basis (x m)) (P.basis ρ ^ n) (P.basis (x (m + n)))
    rw [h, map_zero, add_comm m n, hx.adjoint_pow_apply_add] at h'
    exact P.adjoint_apply_basis_ne_zero_iff.2 ⟨P.one, by simp [P.basis_one]⟩ h'
  have h0 := (P.basis.eq_zero_or_eq_zero_of_add_eq_of_repr_nonneg
    (P.repr_adjoint_basis_nonneg (x m) (x (m + n)))
    (P.repr_adjoint_nonneg hr (P.basis.repr_self_nonneg (x (m + n)))) hsum).resolve_left hne
  rw [← hx.adjoint_pow_apply_add m n, adjoint_adjoint_comm, h0, map_zero]

/-- On the terms of a canonical sequence `x` over `ρ`, the operator `xₘ*` is the `m`-th power of
`ρ*`: `xₘ* xₙ = (ρᵐ)* xₙ`. -/
theorem adjoint_apply_eq_adjoint_pow_apply (hx : P.IsCanonicalSequence ρ x) (m n : ℕ) :
    P.adjoint (P.basis (x m)) (P.basis (x n)) = P.adjoint (P.basis ρ ^ m) (P.basis (x n)) := by
  obtain ⟨r, -, hadd, hr⟩ := hx.exists_pow_eq_basis_add m
  rw [hadd, map_add, LinearMap.add_apply, hr, add_zero]

/-- `xₘ* xₘ₊ₙ = xₙ` for a canonical sequence `x`. -/
theorem adjoint_apply_add (hx : P.IsCanonicalSequence ρ x) (m n : ℕ) :
    P.adjoint (P.basis (x m)) (P.basis (x (m + n))) = P.basis (x n) := by
  rw [hx.adjoint_apply_eq_adjoint_pow_apply, hx.adjoint_pow_apply_add]

/-- `xₘ₊₁* xₙ₊₁ = xₘ* xₙ` for a canonical sequence `x`. -/
theorem adjoint_succ_succ (hx : P.IsCanonicalSequence ρ x) (m n : ℕ) :
    P.adjoint (P.basis (x (m + 1))) (P.basis (x (n + 1))) =
      P.adjoint (P.basis (x m)) (P.basis (x n)) := by
  rw [hx.adjoint_apply_eq_adjoint_pow_apply (m + 1), hx.adjoint_apply_eq_adjoint_pow_apply m,
    pow_succ', adjoint_mul, LinearMap.comp_apply, hx.adjoint_succ]

/-- Let `x` be a canonical sequence over `ρ`. Among the basis elements `α` occurring in `ρᵐ`, only
`xₘ` has an adjoint operator that does not kill `x`: if `α ≠ xₘ`, then `α* xₙ = 0` for every `n`. -/
theorem adjoint_basis_apply_eq_zero_of_repr_pow_ne_zero (hx : P.IsCanonicalSequence ρ x) {α : Ω}
    {m : ℕ} (hα : P.basis.repr (P.basis ρ ^ m) α ≠ 0) (hne : α ≠ x m) (n : ℕ) :
    P.adjoint (P.basis α) (P.basis (x n)) = 0 := by
  obtain ⟨r, hr, hadd, hr0⟩ := hx.exists_pow_eq_basis_add m
  refine P.adjoint_basis_apply_eq_zero_of_repr_ne_zero hr (P.basis.repr_self_nonneg (x n))
    (hr0 n) ?_
  rwa [hadd, map_add, add_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
    zero_add] at hα

/-- If two canonical sequences `x` and `y` over the same basis element differ at the index `m`, then
`yₘ* xₙ = 0` for every `n`. Over a primitive basis element this applies to two different canonical
sequences and `m ≥ 2` (`apply_ne_apply`). -/
theorem adjoint_apply_eq_zero_of_ne (hx : P.IsCanonicalSequence ρ x)
    (hy : P.IsCanonicalSequence ρ y) {m : ℕ} (h : x m ≠ y m) (n : ℕ) :
    P.adjoint (P.basis (y m)) (P.basis (x n)) = 0 :=
  hx.adjoint_basis_apply_eq_zero_of_repr_pow_ne_zero
    ((hy.repr_pow_apply m).trans_ne one_ne_zero) h.symm n

/-- `xₘ* xₙ = 0` for `n < m` and a canonical sequence `x` over a basis element of positive
degree. -/
theorem adjoint_apply_eq_zero_of_lt (hρ : 0 < P.deg ρ) (hx : P.IsCanonicalSequence ρ x) {m n : ℕ}
    (h : n < m) :
    P.adjoint (P.basis (x m)) (P.basis (x n)) = 0 := by
  by_contra h0
  obtain ⟨γ, hγ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 h0
  have hdeg := P.deg_eq_add_of_repr_mul_ne_zero hγ
  have := Nat.mul_lt_mul_of_pos_right h hρ
  rw [hx.deg_apply, hx.deg_apply] at hdeg
  omega

/-- If `x` is a canonical sequence over a primitive basis element `ρ`, then `σ* xₙ = 0` for every
primitive basis element `σ ≠ ρ` and every `n`. -/
theorem adjoint_basis_apply_eq_zero_of_ne (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) {σ : Ω} (hσ : Bialgebra.IsPrimitiveElem ℤ (P.basis σ))
    (hne : σ ≠ ρ) (n : ℕ) : P.adjoint (P.basis σ) (P.basis (x n)) = 0 := by
  induction n with
  | zero => rw [hx.apply_zero, P.basis_one, adjoint_apply_one, hσ.counit_eq_zero, zero_smul]
  | succ n ih =>
    refine P.adjoint_apply_basis_eq_zero_of_repr_ne_zero (P.basis.repr_self_nonneg σ)
      (P.mul_repr_nonneg ρ (x n)) ?_
      ((repr_mul_basis_of_adjoint_eq (hx.adjoint_succ n)).trans_ne one_ne_zero)
    rw [P.adjoint_basis_basis_mul_of_ne hσ hρ hne, ih, mul_zero]

/-- **Characterization of the terms of a canonical sequence**: if `x` and `y` are two different
canonical sequences over a primitive basis element `ρ`, then a basis element `α` is a term of `x` if
and only if `y₂* α = 0` and `σ* α = 0` for all primitive basis elements `σ ≠ ρ`. The second
condition is empty if `ρ` is the only primitive basis element. -/
theorem exists_eq_iff (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) {α : Ω} :
    (∃ n, x n = α) ↔ P.adjoint (P.basis (y 2)) (P.basis α) = 0 ∧
      ∀ σ, Bialgebra.IsPrimitiveElem ℤ (P.basis σ) → σ ≠ ρ →
        P.adjoint (P.basis σ) (P.basis α) = 0 := by
  have hxy2 : x 2 ≠ y 2 := hx.apply_ne_apply hρ hy hxy le_rfl
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨hx.adjoint_apply_eq_zero_of_ne hy hxy2 n, fun σ hσ hne =>
      hx.adjoint_basis_apply_eq_zero_of_ne hρ hσ hne n⟩
  rintro ⟨h2, hα⟩
  induction hN : P.deg α using Nat.strong_induction_on generalizing α with
  | _ N ih =>
  subst hN
  rcases eq_or_ne α P.one with rfl | hα1
  · exact ⟨0, hx.apply_zero⟩
  have hd := (P.isPrimitiveElem_basis_iff.1 hρ).1
  -- By exhaustion `ρ* α ≠ 0`, so `α` occurs in `ρ * δ` for a basis element `δ`.
  obtain ⟨σ, hσ, h⟩ := P.exists_isPrimitiveElem_adjoint_basis_ne_zero (P.deg_pos_iff.2 hα1)
  obtain rfl : σ = ρ := by_contra fun hne => h (hα σ hσ hne)
  obtain ⟨δ, hδ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 h
  have hkill {β : Ω} (hβ : P.adjoint (P.basis β) (P.basis α) = 0) :
      P.adjoint (P.basis β) (P.basis δ) = 0 :=
    P.adjoint_apply_basis_eq_zero_of_repr_ne_zero (P.basis.repr_self_nonneg β)
      (P.repr_adjoint_basis_nonneg σ α) (by rw [adjoint_adjoint_comm, hβ, map_zero])
      (by rwa [repr_adjoint_basis])
  have hdeg := P.deg_eq_add_of_repr_mul_ne_zero hδ
  -- By induction `δ` is a term `xₘ`.
  obtain ⟨m, rfl⟩ := ih (P.deg δ) (by omega) (hkill h2) (fun τ hτ hne => hkill (hα τ hτ hne)) rfl
  refine ⟨m + 1, ?_⟩
  cases m with
  | zero =>
    rw [hx.apply_zero, P.basis_one, mul_one, Module.Basis.repr_self] at hδ
    rw [zero_add, hx.apply_one]
    exact by_contra fun hne => hδ (Finsupp.single_eq_of_ne (Ne.symm hne))
  | succ m =>
    -- `ρ * xₘ₊₁ = xₘ₊₂ + β`, and `y₂*` kills the first summand but not the second.
    obtain ⟨β, -, hadd⟩ := exists_basis_mul_basis_eq_basis_add hρ (hx.adjoint_succ (m + 1))
      (hx.adjoint_succ m)
    have hβ : P.adjoint (P.basis (y 2)) (P.basis β) = P.basis (x m) := by
      have h := congr(P.adjoint (P.basis (y 2)) $hadd)
      rwa [P.adjoint_apply_mul_left_of_isPrimitiveElem hρ, map_add,
        hx.adjoint_apply_eq_zero_of_ne hy hxy2, hx.adjoint_apply_eq_zero_of_ne hy hxy2,
        hy.adjoint_succ, hy.apply_one, hx.adjoint_succ, mul_zero, zero_add, zero_add,
        eq_comm] at h
    by_contra hne
    have hαβ : β ≠ α := by
      rintro rfl
      exact P.basis.ne_zero (x m) (hβ.symm.trans h2)
    simp [hadd, Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne hαβ.symm] at hδ

/-- If `x` is a canonical sequence over a primitive basis element and `α` is a basis element with
`α* xₙ ≠ 0` for some `n`, then `α` is a term of `x`. -/
theorem exists_eq_of_adjoint_ne_zero (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) {α : Ω} {n : ℕ}
    (h : P.adjoint (P.basis α) (P.basis (x n)) ≠ 0) : ∃ m, x m = α := by
  obtain ⟨y, hy, hxy⟩ := P.exists_isCanonicalSequence_ne hρ x
  have hkill {β : Ω} (hβ : P.adjoint (P.basis β) (P.basis (x n)) = 0) :
      P.adjoint (P.basis β) (P.basis α) = 0 :=
    P.adjoint_apply_basis_eq_zero_of_adjoint_basis_apply_ne_zero (P.basis.repr_self_nonneg β)
      (P.basis.repr_self_nonneg (x n)) hβ h
  have hxy2 : x 2 ≠ y 2 := hx.apply_ne_apply hρ hy hxy le_rfl
  exact (hx.exists_eq_iff hρ hy hxy).2 ⟨hkill (hx.adjoint_apply_eq_zero_of_ne hy hxy2 n),
    fun σ hσ hne => hkill (hx.adjoint_basis_apply_eq_zero_of_ne hρ hσ hne n)⟩

/-! ### Comultiplication and the alternating relation -/

/-- **Comultiplication of a canonical sequence** `x` over a primitive basis element:
`Δ xₙ = ∑ᵢ₊ⱼ₌ₙ xᵢ ⊗ xⱼ`. -/
theorem comul_basis_apply (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (n : ℕ) :
    Coalgebra.comul (R := ℤ) (P.basis (x n)) =
      ∑ p ∈ antidiagonal n, P.basis (x p.1) ⊗ₜ P.basis (x p.2) := by
  classical
  have hd := (P.isPrimitiveElem_basis_iff.1 hρ).1
  refine (P.basis.tensorProduct P.basis).ext_elem fun ⟨α, β⟩ => ?_
  rw [P.comul_repr, ← repr_adjoint_basis]
  simp only [map_sum, sum_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, smul_eq_mul]
  by_cases hα : ∃ m, x m = α
  · obtain ⟨m, rfl⟩ := hα
    have hzero (p : ℕ × ℕ) (hp : p.1 ≠ m) : Finsupp.single (x p.2) (1 : ℤ) β *
        Finsupp.single (x p.1) 1 (x m) = 0 := by
      rw [Finsupp.single_eq_of_ne ((hx.injective hd).ne hp.symm), mul_zero]
    rcases lt_or_ge n m with h | h
    · rw [hx.adjoint_apply_eq_zero_of_lt hd h, map_zero, zero_apply]
      refine (sum_eq_zero fun p hp => hzero p ?_).symm
      have := mem_antidiagonal.1 hp
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hx.adjoint_apply_add, Module.Basis.repr_self,
        sum_eq_single_of_mem (m, k) (by simp) fun p hp hne => hzero p fun h => hne ?_]
      · simp
      · have := mem_antidiagonal.1 hp
        exact Prod.ext h (by simp only; omega)
  · have h0 : P.adjoint (P.basis α) (P.basis (x n)) = 0 :=
      by_contra fun h => hα (hx.exists_eq_of_adjoint_ne_zero hρ h)
    rw [h0, map_zero, zero_apply]
    exact (sum_eq_zero fun p _ => by
      rw [Finsupp.single_eq_of_ne fun h => hα ⟨p.1, h.symm⟩, mul_zero]).symm

/-- If `x` and `y` are two different canonical sequences over a primitive basis element `ρ`, then
`yₘ₊₁* (xₖ * b) = xₖ * yₘ₊₁* b + (ρ* xₖ) * yₘ* b`. -/
theorem adjoint_succ_apply_mul (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) (m k : ℕ)
    (b : H) : P.adjoint (P.basis (y (m + 1))) (P.basis (x k) * b) =
      P.basis (x k) * P.adjoint (P.basis (y (m + 1))) b +
        P.adjoint (P.basis ρ) (P.basis (x k)) * P.adjoint (P.basis (y m)) b := by
  -- In the Leibniz rule for `Δ yₘ₊₁` only the terms with `y₀* xₖ` and `y₁* xₖ = ρ* xₖ` survive.
  rw [P.adjoint_apply_mul (hy.comul_basis_apply hρ (m + 1)), Nat.sum_antidiagonal_succ,
    sum_eq_single_of_mem (0, m) (by simp) fun p hp hne => ?_]
  · simp [hy.apply_zero, P.basis_one, hy.apply_one]
  · have hp1 : p.1 ≠ 0 := fun h =>
      hne (Prod.ext h (by have := mem_antidiagonal.1 hp; simp only; omega))
    rw [hx.adjoint_apply_eq_zero_of_ne hy (hx.apply_ne_apply hρ hy hxy (by omega)), zero_mul]

/-- If `x` and `y` are two different canonical sequences over a primitive basis element, then the
operators `yₘ₊₁*` kill the alternating sum `∑ₖ (-1)ᵏ xₖ yₙ₋ₖ`. -/
private theorem adjoint_succ_alternating_sum (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) (m n : ℕ) :
    P.adjoint (P.basis (y (m + 1)))
      (∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.1 • (P.basis (x p.1) * P.basis (y p.2))) = 0 := by
  have hy1 : P.adjoint (P.basis (y (m + 1))) 1 = 0 := by
    rw [← P.basis_one, ← hy.apply_zero,
      hy.adjoint_apply_eq_zero_of_lt (P.isPrimitiveElem_basis_iff.1 hρ).1 m.succ_pos]
  have hρ1 : P.adjoint (P.basis ρ) 1 = 0 := by
    rw [adjoint_apply_one, hρ.counit_eq_zero, zero_smul]
  cases n with
  | zero => simp [hx.apply_zero, hy.apply_zero, P.basis_one, hy1]
  | succ n =>
    -- The two summands of `adjoint_succ_apply_mul` telescope.
    simp only [map_sum, map_smul, hx.adjoint_succ_apply_mul hρ hy hxy, smul_add, sum_add_distrib]
    rw [Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ]
    simp only [hx.apply_zero, hy.apply_zero, P.basis_one, hy1, hρ1, zero_mul, mul_zero, smul_zero,
      zero_add, hx.adjoint_succ, hy.adjoint_succ_succ, ← sum_add_distrib, ← add_smul, pow_succ]
    simp

/-- **The alternating relation** between two different canonical sequences `x` and `y` over a
primitive basis element: `∑ₖ (-1)ᵏ xₖ yₙ₋ₖ = 0` for `n ≥ 1`. -/
theorem sum_antidiagonal_neg_one_pow_smul_mul_eq_zero
    (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) (hx : P.IsCanonicalSequence ρ x)
    (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.1 • (P.basis (x p.1) * P.basis (y p.2)) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← P.inner_self_eq_zero_iff]
  -- Pairing the sum `S` with its terms, only `xₙ₊₁ * y₀` contributes, and `⟪S, xₙ₊₁⟫ = 0`.
  have hker := hx.adjoint_succ_alternating_sum hρ hy hxy (n := n + 1)
  have htop : P.inner (∑ p ∈ antidiagonal (n + 1), (-1 : ℤ) ^ p.1 •
      (P.basis (x p.1) * P.basis (y p.2))) (P.basis (x (n + 1))) = 0 := by
    have hterm (k j : ℕ) : P.inner (P.basis (x k) * P.basis (y j)) (P.basis (x (n + 1))) =
        P.inner (P.basis (x k)) (P.adjoint (P.basis (y j)) (P.basis (x (n + 1)))) := by
      rw [inner_adjoint_right, P.mul_comm]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hterm]
    rw [Nat.sum_antidiagonal_succ', sum_eq_single_of_mem (n, 0) (by simp) fun p hp hne => ?_]
    · simp [hy.apply_zero, P.basis_one, hy.apply_one, hx.adjoint_succ, pow_succ]
    · have hp2 : p.2 ≠ 0 := fun h =>
        hne (Prod.ext (by have := mem_antidiagonal.1 hp; simp only; omega) h)
      rw [hx.adjoint_apply_eq_zero_of_ne hy (hx.apply_ne_apply hρ hy hxy (by omega)), map_zero,
        smul_zero]
  generalize hS : ∑ p ∈ antidiagonal (n + 1), (-1 : ℤ) ^ p.1 •
    (P.basis (x p.1) * P.basis (y p.2)) = S at hker htop ⊢
  rw [← congr(P.inner S $hS), map_sum]
  refine sum_eq_zero fun p hp => ?_
  rw [map_smul, P.mul_comm, ← inner_adjoint]
  obtain ⟨k, j⟩ := p
  cases j with
  | zero =>
    obtain rfl : k = n + 1 := by simpa using hp
    rw [hy.apply_zero, P.basis_one, adjoint_one, LinearMap.id_apply, htop, smul_zero]
  | succ j => rw [hker, map_zero, LinearMap.zero_apply, smul_zero]

end IsCanonicalSequence

end PSHAlgebra

end TauCeti
