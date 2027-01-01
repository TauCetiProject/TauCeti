/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.FilteredAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition

/-!
# The filtered algebra of classical pseudodifferential operators on a manifold

Let `M` be a manifold modelled on `ℝⁿ`, and write `Ψ^m` for the classical pseudodifferential
operators of order `m` on the complex-valued smooth functions on `M`
(`TauCeti.classicalPseudodifferentialOperators`). Composition adds orders, the identity has
order `0`, operators of order `m - 1` have order `m`, and the operators of order `-∞`
(`TauCeti.smoothingPseudodifferentialOperators`) are absorbed by composition with any classical
operator. This file packages these facts in the language of filtered algebras and quotient
algebras (Melrose, *Introduction to Microlocal Analysis*, §5.3).

* **Grading by real orders.** The family `m ↦ Ψ^m` of submodules of the endomorphisms of
  `C^∞(M, ℂ)` is a graded monoid indexed by `ℝ`: `1 ∈ Ψ^0` and `Ψ^m Ψ^m' ⊆ Ψ^(m + m')`
  (`TauCeti.instGradedMonoidClassicalPseudodifferentialOperators`). Orders whose difference is
  not an integer only share the operators of order `-∞`
  (`TauCeti.classicalPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators`),
  and on a nonempty manifold of positive dimension `Ψ^m' ⊆ Ψ^m` holds only when `m - m'` is a
  natural number (`TauCeti.classicalPseudodifferentialOperators_le_iff`).
* **Filtration by integer orders.** The family `k ↦ Ψ^k` over `k ∈ ℤ` is increasing, so it is a
  ring filtration of the endomorphisms of `C^∞(M, ℂ)` in the sense of Mathlib's
  `IsRingFiltration`, with `Ψ^(k - 1)` as the part below `k`
  (`TauCeti.instIsRingFiltrationClassicalPseudodifferentialOperators`). Its union is the
  subalgebra `Ψ^ℤ` of the operators of integer order
  (`TauCeti.classicalPseudodifferentialAlgebra`), whose underlying submodule is
  `⨆ k : ℤ, Ψ^k` (`TauCeti.toSubmodule_classicalPseudodifferentialAlgebra`).
* **Operators of all real orders.** The operators of arbitrary real orders generate the algebra
  `Ψ^ℝ` of their finite sums (`TauCeti.classicalPseudodifferentialRealOrderAlgebra`), which
  contains `Ψ^ℤ`. A sum of operators of two orders whose difference is not an integer need not be
  classical of any order.
* **The full symbol quotient.** The operators of order `-∞` form a two-sided ideal of `Ψ^ℝ`
  (`TauCeti.smoothingPseudodifferentialTwoSidedIdeal`), and the quotient algebra `Ψ^ℝ / Ψ^{-∞}`
  is the full symbol algebra (`TauCeti.ClassicalFullSymbolAlgebra`). Two operators have the same
  class (`TauCeti.classicalFullSymbol`) exactly when they differ by an operator of order `-∞`
  (`TauCeti.classicalFullSymbol_eq_classicalFullSymbol_iff`). The principal symbol of order `m`
  only depends on this class
  (`TauCeti.classicalPrincipalSymbol_eq_of_classicalFullSymbol_eq`), and on a σ-compact manifold
  every elliptic operator of real order is a unit of the full symbol algebra, its inverse being
  the class of a parametrix (`TauCeti.IsClassicalElliptic.isUnit_classicalFullSymbol`).
* **The graded pieces.** The principal symbol `σ_m` vanishes exactly on `Ψ^(m-1)`
  (`TauCeti.ker_classicalPrincipalSymbolLinearMap`) and, on a σ-compact manifold, takes every
  smooth positively homogeneous function of degree `m` on the cotangent bundle as a value
  (`TauCeti.classicalPrincipalSymbolLinearMap_surjective`), so it identifies each graded piece
  `Ψ^m / Ψ^(m-1)` of the filtration with these functions; it is multiplicative
  (`TauCeti.classicalPrincipalSymbol_comp`).

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (composition
  of properly supported operators and parametrices of elliptic operators).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-! ### The grading by real orders and the filtration by integer orders -/

/-- **The classical pseudodifferential operators are graded by their real orders**: the identity
has order `0` and the composition of operators of orders `m` and `m'` has order `m + m'`. -/
instance instGradedMonoidClassicalPseudodifferentialOperators :
    SetLike.GradedMonoid (classicalPseudodifferentialOperators (n := n) (M := M)) where
  one_mem := by
    rw [Module.End.one_eq_id]
    exact id_mem_classicalPseudodifferentialOperators
  mul_mem _ _ _ _ hP hQ := by
    rw [Module.End.mul_eq_comp]
    exact comp_mem_classicalPseudodifferentialOperators hP hQ

/-- The classical pseudodifferential operators of integer orders form a graded monoid indexed
by `ℤ`. -/
instance instGradedMonoidClassicalPseudodifferentialOperatorsInt :
    SetLike.GradedMonoid
      fun k : ℤ ↦ classicalPseudodifferentialOperators (n := n) (M := M) k where
  one_mem := by
    rw [Int.cast_zero]
    exact SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hP hQ := by
    rw [Int.cast_add]
    exact SetLike.GradedMul.mul_mem hP hQ

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The classical pseudodifferential operators of integer order increase with the order. -/
theorem monotone_classicalPseudodifferentialOperators_int :
    Monotone fun k : ℤ ↦ classicalPseudodifferentialOperators (n := n) (M := M) k :=
  monotone_int_of_le_succ fun k ↦ classicalPseudodifferentialOperators_le 1 (by push_cast; ring)

/-- **The filtered algebra of classical pseudodifferential operators.** The classical
pseudodifferential operators `Ψ^k` of integer order `k` form a ring filtration of the
endomorphisms of `C^∞(M, ℂ)`, the part below `Ψ^k` being `Ψ^(k - 1)`. -/
instance instIsRingFiltrationClassicalPseudodifferentialOperators :
    IsRingFiltration (fun k : ℤ ↦ classicalPseudodifferentialOperators (n := n) (M := M) k)
      fun k ↦ classicalPseudodifferentialOperators ((k - 1 : ℤ) : ℝ) :=
  IsRingFiltration.mk_int _ monotone_classicalPseudodifferentialOperators_int

/-! ### The algebra of operators of integer order -/

variable (n M) in
/-- The **algebra `Ψ^ℤ` of classical pseudodifferential operators of integer order** on `M`: the
operators on `C^∞(M, ℂ)` which are classical pseudodifferential operators of some integer order.
It is the union of the ring filtration
`TauCeti.instIsRingFiltrationClassicalPseudodifferentialOperators`. -/
def classicalPseudodifferentialAlgebra :
    Subalgebra ℂ (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  carrier := {P | ∃ k : ℤ, P ∈ classicalPseudodifferentialOperators (k : ℝ)}
  mul_mem' := fun ⟨k, hP⟩ ⟨l, hQ⟩ ↦
    ⟨k + l, SetLike.GradedMul.mul_mem
      (A := fun k : ℤ ↦ classicalPseudodifferentialOperators (n := n) (M := M) k) hP hQ⟩
  add_mem' := fun ⟨k, hP⟩ ⟨l, hQ⟩ ↦
    ⟨max k l, add_mem (monotone_classicalPseudodifferentialOperators_int (le_max_left k l) hP)
      (monotone_classicalPseudodifferentialOperators_int (le_max_right k l) hQ)⟩
  algebraMap_mem' c := ⟨0, by
    rw [Int.cast_zero, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)⟩

@[simp]
theorem mem_classicalPseudodifferentialAlgebra_iff
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    P ∈ classicalPseudodifferentialAlgebra n M ↔
      ∃ k : ℤ, P ∈ classicalPseudodifferentialOperators (k : ℝ) :=
  Iff.rfl

/-- A classical pseudodifferential operator of integer order lies in `Ψ^ℤ`. -/
theorem mem_classicalPseudodifferentialAlgebra_of_mem {k : ℤ}
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators (k : ℝ)) :
    P ∈ classicalPseudodifferentialAlgebra n M :=
  ⟨k, hP⟩

/-- The underlying submodule of `Ψ^ℤ` is the union `⨆ k : ℤ, Ψ^k` of the filtration. -/
theorem toSubmodule_classicalPseudodifferentialAlgebra :
    Subalgebra.toSubmodule (classicalPseudodifferentialAlgebra n M) =
      ⨆ k : ℤ, classicalPseudodifferentialOperators (n := n) (M := M) k := by
  ext P
  rw [Subalgebra.mem_toSubmodule, mem_classicalPseudodifferentialAlgebra_iff,
    Submodule.mem_iSup_of_directed _
      monotone_classicalPseudodifferentialOperators_int.directed_le]

/-- The operators of order `-∞` have every integer order, so they lie in `Ψ^ℤ`. -/
theorem mem_classicalPseudodifferentialAlgebra_of_mem_smoothingPseudodifferentialOperators
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ smoothingPseudodifferentialOperators) :
    P ∈ classicalPseudodifferentialAlgebra n M :=
  ⟨0, smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hP⟩

/-! ### The algebra of operators of all real orders -/

variable (n M) in
/-- The **algebra `Ψ^ℝ` generated by the classical pseudodifferential operators of all real orders**
on `M`. It is the range of the canonical map `⨁ m, Ψ^m → End C^∞(M, ℂ)`, so its elements are the
finite sums of classical operators of arbitrary real orders. Such a sum need not be a classical
operator of a single order: classical expansions descend in integer steps, so `Ψ^m' ⊆ Ψ^m` is only
available when `m - m'` is a natural number. -/
def classicalPseudodifferentialRealOrderAlgebra :
    Subalgebra ℂ (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  (DirectSum.coeAlgHom (classicalPseudodifferentialOperators (n := n) (M := M))).range

/-- The underlying submodule of `Ψ^ℝ` is the sum `⨆ m : ℝ, Ψ^m`. -/
theorem toSubmodule_classicalPseudodifferentialRealOrderAlgebra :
    Subalgebra.toSubmodule (classicalPseudodifferentialRealOrderAlgebra n M) =
      ⨆ m : ℝ, classicalPseudodifferentialOperators (n := n) (M := M) m :=
  (Submodule.iSup_eq_toSubmodule_range _).symm

/-- An operator lies in `Ψ^ℝ` exactly when it lies in the sum `⨆ m : ℝ, Ψ^m`. -/
theorem mem_classicalPseudodifferentialRealOrderAlgebra_iff
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    P ∈ classicalPseudodifferentialRealOrderAlgebra n M ↔
      P ∈ ⨆ m : ℝ, classicalPseudodifferentialOperators m := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_classicalPseudodifferentialRealOrderAlgebra]

/-- A classical pseudodifferential operator of any real order lies in `Ψ^ℝ`. -/
theorem mem_classicalPseudodifferentialRealOrderAlgebra_of_mem {m : ℝ}
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    P ∈ classicalPseudodifferentialRealOrderAlgebra n M :=
  mem_classicalPseudodifferentialRealOrderAlgebra_iff.2 (Submodule.mem_iSup_of_mem m hP)

/-- The operators of integer order form a subalgebra of the operators of all real orders. -/
theorem classicalPseudodifferentialAlgebra_le_realOrderAlgebra :
    classicalPseudodifferentialAlgebra n M ≤ classicalPseudodifferentialRealOrderAlgebra n M :=
  fun _ ⟨_, hP⟩ ↦ mem_classicalPseudodifferentialRealOrderAlgebra_of_mem hP

/-- **Induction on operators of all real orders.** A property of the operators in `Ψ^ℝ` which holds
for the classical operators of every order and is stable under sums holds on `Ψ^ℝ`. -/
theorem classicalPseudodifferentialRealOrderAlgebra_induction
    {motive : ∀ P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      P ∈ classicalPseudodifferentialRealOrderAlgebra n M → Prop}
    (mem : ∀ (m : ℝ) (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (hP : P ∈ classicalPseudodifferentialOperators m),
      motive P (mem_classicalPseudodifferentialRealOrderAlgebra_of_mem hP))
    (add : ∀ P Q hP hQ, motive P hP → motive Q hQ → motive (P + Q) (add_mem hP hQ))
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialRealOrderAlgebra n M) : motive P hP := by
  have h {Q : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :=
    mem_classicalPseudodifferentialRealOrderAlgebra_iff (P := Q)
  exact Submodule.iSup_induction' _ (motive := fun Q hQ ↦ motive Q (h.2 hQ)) mem
    (mem 0 0 (zero_mem _)) (fun P Q hP hQ ↦ add P Q (h.2 hP) (h.2 hQ)) (h.1 hP)

/-! ### The full symbol algebra -/

variable (n M) in
/-- The **operators of order `-∞` form a two-sided ideal** of the algebra `Ψ^ℝ` of classical
pseudodifferential operators of all real orders: they absorb composition on either side
(`TauCeti.comp_mem_smoothingPseudodifferentialOperators_of_left`,
`TauCeti.comp_mem_smoothingPseudodifferentialOperators_of_right`). -/
def smoothingPseudodifferentialTwoSidedIdeal :
    TwoSidedIdeal (classicalPseudodifferentialRealOrderAlgebra n M) :=
  TwoSidedIdeal.mk'
    {P | (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
      smoothingPseudodifferentialOperators}
    (zero_mem _) (fun hP hQ ↦ add_mem hP hQ) (fun hP ↦ neg_mem hP)
    (fun {P Q} hQ ↦ classicalPseudodifferentialRealOrderAlgebra_induction
      (motive := fun P _ ↦ P ∘ₗ Q.val ∈ smoothingPseudodifferentialOperators)
      (fun _ _ hP ↦ comp_mem_smoothingPseudodifferentialOperators_of_right hP hQ)
      (fun P P' _ _ hP hP' ↦ by rw [LinearMap.add_comp]; exact add_mem hP hP') P.property)
    (fun {P Q} hP ↦ classicalPseudodifferentialRealOrderAlgebra_induction
      (motive := fun Q _ ↦ P.val ∘ₗ Q ∈ smoothingPseudodifferentialOperators)
      (fun _ _ hQ ↦ comp_mem_smoothingPseudodifferentialOperators_of_left hP hQ)
      (fun Q Q' _ _ hQ hQ' ↦ by rw [LinearMap.comp_add]; exact add_mem hQ hQ') Q.property)

@[simp]
theorem mem_smoothingPseudodifferentialTwoSidedIdeal_iff
    {P : classicalPseudodifferentialRealOrderAlgebra n M} :
    P ∈ smoothingPseudodifferentialTwoSidedIdeal n M ↔
      (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
        smoothingPseudodifferentialOperators :=
  TwoSidedIdeal.mem_mk' ..

variable (n M) in
/-- The **full symbol algebra** `Ψ^ℝ / Ψ^{-∞}` of `M`: the classical pseudodifferential
operators of all real orders modulo the operators of order `-∞`. The name reflects that an operator
of a given order is determined modulo order `-∞` by its full symbols in the charts of a covering
family (`TauCeti.sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol`). -/
abbrev ClassicalFullSymbolAlgebra : Type _ :=
  (smoothingPseudodifferentialTwoSidedIdeal n M).ringCon.Quotient

variable (n M) in
/-- The **full symbol** of a classical pseudodifferential operator: its class modulo the operators
of order `-∞`, as an algebra map from `Ψ^ℝ` onto `TauCeti.ClassicalFullSymbolAlgebra`. -/
def classicalFullSymbol :
    classicalPseudodifferentialRealOrderAlgebra n M →ₐ[ℂ] ClassicalFullSymbolAlgebra n M :=
  (smoothingPseudodifferentialTwoSidedIdeal n M).ringCon.mkₐ ℂ

/-- The full symbol of `P` is the class of `P` in the quotient `Ψ^ℝ / Ψ^{-∞}`. -/
theorem classicalFullSymbol_apply (P : classicalPseudodifferentialRealOrderAlgebra n M) :
    classicalFullSymbol n M P = (P : ClassicalFullSymbolAlgebra n M) :=
  (rfl)

theorem classicalFullSymbol_surjective : Function.Surjective (classicalFullSymbol n M) :=
  RingCon.mkₐ_surjective _

/-- **Two operators have the same full symbol exactly when they differ by an operator of order
`-∞`.** -/
theorem classicalFullSymbol_eq_classicalFullSymbol_iff
    {P Q : classicalPseudodifferentialRealOrderAlgebra n M} :
    classicalFullSymbol n M P = classicalFullSymbol n M Q ↔
      (P - Q : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
        smoothingPseudodifferentialOperators := by
  rw [classicalFullSymbol, RingCon.mkₐ_apply, RingCon.mkₐ_apply, RingCon.eq,
    TwoSidedIdeal.rel_iff, mem_smoothingPseudodifferentialTwoSidedIdeal_iff, Subalgebra.coe_sub]

/-- **The full symbol of an operator vanishes exactly when it has order `-∞`.** -/
theorem classicalFullSymbol_eq_zero_iff {P : classicalPseudodifferentialRealOrderAlgebra n M} :
    classicalFullSymbol n M P = 0 ↔
      (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
        smoothingPseudodifferentialOperators := by
  rw [← map_zero (classicalFullSymbol n M), classicalFullSymbol_eq_classicalFullSymbol_iff,
    ZeroMemClass.coe_zero, sub_zero]

/-- **The full symbol of an operator is `1` exactly when the operator differs from the identity
by an operator of order `-∞`.** -/
@[simp]
theorem classicalFullSymbol_eq_one_iff {P : classicalPseudodifferentialRealOrderAlgebra n M} :
    classicalFullSymbol n M P = 1 ↔
      (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) - LinearMap.id ∈
        smoothingPseudodifferentialOperators := by
  rw [← map_one (classicalFullSymbol n M), classicalFullSymbol_eq_classicalFullSymbol_iff,
    Subalgebra.coe_one, Module.End.one_eq_id]

/-- For a submodule `S` of operators containing those of order `-∞`, the full symbol of `P` is the
full symbol of an operator in `S` exactly when `P ∈ S`. -/
theorem classicalFullSymbol_mem_map_comap_iff
    {S : Submodule ℂ (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)}
    (hS : smoothingPseudodifferentialOperators ≤ S)
    {P : classicalPseudodifferentialRealOrderAlgebra n M} :
    classicalFullSymbol n M P ∈
      (S.comap (classicalPseudodifferentialRealOrderAlgebra n M).val.toLinearMap).map
        (classicalFullSymbol n M).toLinearMap ↔ P.val ∈ S :=
  SetLike.ext_iff.1 (Submodule.comap_map_eq_self (f := (classicalFullSymbol n M).toLinearMap)
    (p := S.comap (classicalPseudodifferentialRealOrderAlgebra n M).val.toLinearMap)
    fun _ hQ ↦ hS (classicalFullSymbol_eq_zero_iff.1 (LinearMap.mem_ker.1 hQ))) P

/-- **The principal symbol only depends on the full symbol.** If two operators in `Ψ^ℝ` have the
same full symbol, they have the same principal symbol of every order `m`. If one of them does not
have order `m`, neither does the other, and both principal symbols of order `m` are `0` by
convention. -/
theorem classicalPrincipalSymbol_eq_of_classicalFullSymbol_eq {m : ℝ}
    {P Q : classicalPseudodifferentialRealOrderAlgebra n M}
    (hPQ : classicalFullSymbol n M P = classicalFullSymbol n M Q) :
    classicalPrincipalSymbol m P.val = classicalPrincipalSymbol m Q.val := by
  have hR := smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m - 1)
    (classicalFullSymbol_eq_classicalFullSymbol_iff.1 hPQ)
  ext x ξ
  rw [← add_sub_cancel Q.val P.val, classicalPrincipalSymbol_add_of_mem_sub_one hR]

/-- **The full symbol of a parametrix.** On a σ-compact manifold, an elliptic classical
pseudodifferential operator `P` of real order `m` has a parametrix `Q` of order `-m`, inverting `P`
modulo operators of order `-∞`
(`TauCeti.isClassicalElliptic_iff_exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`). So
the full symbols of `P` and `Q` are inverse to each other. -/
theorem IsClassicalElliptic.exists_classicalFullSymbol_mul_eq_one [SigmaCompactSpace M] {m : ℝ}
    {P : classicalPseudodifferentialRealOrderAlgebra n M}
    (hP : (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
      classicalPseudodifferentialOperators m)
    (hPe : IsClassicalElliptic m P.val) :
    ∃ Q : classicalPseudodifferentialRealOrderAlgebra n M,
      (Q : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
        classicalPseudodifferentialOperators (-m) ∧
      classicalFullSymbol n M P * classicalFullSymbol n M Q = 1 ∧
      classicalFullSymbol n M Q * classicalFullSymbol n M P = 1 := by
  obtain ⟨Q, hQ, hPQ, hQP⟩ :=
    (isClassicalElliptic_iff_exists_comp_sub_id_mem_smoothingPseudodifferentialOperators hP).1
      hPe
  refine ⟨⟨Q, mem_classicalPseudodifferentialRealOrderAlgebra_of_mem hQ⟩, hQ, ?_, ?_⟩ <;>
    rw [← map_mul, classicalFullSymbol_eq_one_iff, Subalgebra.coe_mul, Module.End.mul_eq_comp]
  exacts [hPQ, hQP]

/-- **Elliptic operators are units of the full symbol algebra.** On a σ-compact manifold, the full
symbol of an elliptic classical pseudodifferential operator of real order is invertible, with
inverse the full symbol of a parametrix. -/
theorem IsClassicalElliptic.isUnit_classicalFullSymbol [SigmaCompactSpace M] {m : ℝ}
    {P : classicalPseudodifferentialRealOrderAlgebra n M}
    (hP : (P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
      classicalPseudodifferentialOperators m)
    (hPe : IsClassicalElliptic m P.val) :
    IsUnit (classicalFullSymbol n M P) :=
  let ⟨_, _, hPQ, hQP⟩ := hPe.exists_classicalFullSymbol_mul_eq_one hP
  isUnit_iff_exists.2 ⟨_, hPQ, hQP⟩

end TauCeti
