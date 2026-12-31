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
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix

/-!
# The filtered algebra of classical pseudodifferential operators on a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional fibres. Write `Ψ^m(E)` for the classical pseudodifferential operators of
order `m` from the smooth sections of `E` to themselves
(`TauCeti.sectionClassicalPseudodifferentialOperators`). Between different bundles, composition
`Ψ^m'(F, G) ∘ Ψ^m(E, F) ⊆ Ψ^(m' + m)(E, G)` and the inclusions `Ψ^(m - 1)(E, F) ⊆ Ψ^m(E, F)`
make the classical operators a filtered category
(`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.sectionClassicalPseudodifferentialOperators_le`). This file packages the endomorphisms
of one bundle as a filtered algebra, as
`TauCeti.instIsRingFiltrationClassicalPseudodifferentialOperators` does for the complex-valued
functions (Melrose, *Introduction to Microlocal Analysis*, §5.3).

* **Grading and filtration.** The family `m ↦ Ψ^m(E)` is a graded monoid indexed by `ℝ`
  (`TauCeti.instGradedMonoidSectionClassicalPseudodifferentialOperators`); in order `0` the product
  is composition and the unit is the identity
  (`TauCeti.sectionClassicalPseudodifferentialOperators.coe_mul_eq_comp`,
  `TauCeti.sectionClassicalPseudodifferentialOperators.coe_one_eq_id`). Further, `k ↦ Ψ^k(E)`
  over `k ∈ ℤ` is a ring filtration of the endomorphisms of the smooth sections of `E`
  (`TauCeti.instIsRingFiltrationSectionClassicalPseudodifferentialOperators`). Its union is the
  subalgebra `Ψ^ℤ(E)` of the operators of integer order
  (`TauCeti.sectionClassicalPseudodifferentialAlgebra`).
* **Operators of all real orders.** The operators of arbitrary real orders generate the algebra
  `Ψ^ℝ(E)` of their finite sums
  (`TauCeti.sectionClassicalPseudodifferentialRealOrderAlgebra`), which contains `Ψ^ℤ(E)`. A sum
  of operators of two orders whose difference is not an integer need not be classical of any
  order.
* **The full symbol quotient.** The operators of order `-∞`
  (`TauCeti.sectionSmoothingPseudodifferentialOperators`) form a two-sided ideal of `Ψ^ℝ(E)`
  (`TauCeti.sectionSmoothingPseudodifferentialTwoSidedIdeal`), with quotient the full symbol
  algebra `Ψ^ℝ(E) / Ψ^{-∞}(E)` (`TauCeti.SectionClassicalFullSymbolAlgebra`). Two operators have
  the same class (`TauCeti.sectionClassicalFullSymbol`) exactly when they differ by an operator
  of order `-∞` (`TauCeti.sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff`), and
  then they have the same principal symbol
  (`TauCeti.sectionClassicalPrincipalSymbol_eq_of_sectionClassicalFullSymbol_eq`). On a
  σ-compact manifold every elliptic operator of real order is a unit of the full symbol
  algebra (`TauCeti.IsSectionClassicalElliptic.isUnit_sectionClassicalFullSymbol`).

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles and their parametrices).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-! ### The grading by real orders and the filtration by integer orders -/

/-- **The classical pseudodifferential operators on a bundle are graded by their real orders**:
the identity has order `0` and the composition of operators of orders `m` and `m'` has order
`m + m'`. -/
instance instGradedMonoidSectionClassicalPseudodifferentialOperators :
    SetLike.GradedMonoid (sectionClassicalPseudodifferentialOperators (n := n) (M := M)
      (V := V) (E := E) (W := V) (F := E)) where
  one_mem := by
    rw [Module.End.one_eq_id]
    exact id_mem_sectionClassicalPseudodifferentialOperators
  mul_mem _ _ _ _ hP hQ := by
    rw [Module.End.mul_eq_comp]
    exact comp_mem_sectionClassicalPseudodifferentialOperators hP hQ

/-- Multiplication in the algebra of classical pseudodifferential operators of order `0` on a
bundle is composition. -/
theorem sectionClassicalPseudodifferentialOperators.coe_mul_eq_comp
    (a b : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E)
      (W := V) (F := E) 0) :
    (a * b).val = a.val ∘ₗ b.val := by
  rw [SetLike.GradeZero.coe_mul, Module.End.mul_eq_comp]

/-- The unit of the algebra of classical pseudodifferential operators of order `0` on a bundle is
the identity. -/
theorem sectionClassicalPseudodifferentialOperators.coe_one_eq_id :
    (1 : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E)
      (W := V) (F := E) 0).val = LinearMap.id := by
  rw [SetLike.GradeZero.coe_one, Module.End.one_eq_id]

/-- The classical pseudodifferential operators of integer orders on a bundle form a graded monoid
indexed by `ℤ`. -/
instance instGradedMonoidSectionClassicalPseudodifferentialOperatorsInt :
    SetLike.GradedMonoid fun k : ℤ ↦ sectionClassicalPseudodifferentialOperators (n := n)
      (M := M) (V := V) (E := E) (W := V) (F := E) k where
  one_mem := by
    rw [Int.cast_zero]
    exact SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hP hQ := by
    rw [Int.cast_add]
    exact SetLike.GradedMul.mul_mem hP hQ

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] in
/-- The classical pseudodifferential operators of integer order on a bundle increase with the
order. -/
theorem monotone_sectionClassicalPseudodifferentialOperators_int :
    Monotone fun k : ℤ ↦ sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V)
      (E := E) (W := V) (F := E) k :=
  monotone_int_of_le_succ fun k ↦
    sectionClassicalPseudodifferentialOperators_le 1 (by push_cast; ring)

/-- **The filtered algebra of classical pseudodifferential operators on a bundle.** The classical
pseudodifferential operators `Ψ^k(E)` of integer order `k` form a ring filtration of the
endomorphisms of the smooth sections of `E`, the part below `Ψ^k(E)` being `Ψ^(k - 1)(E)`. -/
instance instIsRingFiltrationSectionClassicalPseudodifferentialOperators :
    IsRingFiltration (fun k : ℤ ↦ sectionClassicalPseudodifferentialOperators (n := n) (M := M)
        (V := V) (E := E) (W := V) (F := E) k)
      fun k ↦ sectionClassicalPseudodifferentialOperators ((k - 1 : ℤ) : ℝ) :=
  IsRingFiltration.mk_int _ monotone_sectionClassicalPseudodifferentialOperators_int

/-! ### The algebra of operators of integer order -/

variable (n M V E) in
/-- The **algebra `Ψ^ℤ(E)` of classical pseudodifferential operators of integer order** on the
smooth sections of a bundle `E`: the operators which are classical pseudodifferential operators
of some integer order. It is the union of the ring filtration
`TauCeti.instIsRingFiltrationSectionClassicalPseudodifferentialOperators`. -/
def sectionClassicalPseudodifferentialAlgebra :
    Subalgebra ℂ (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) where
  carrier := {P | ∃ k : ℤ, P ∈ sectionClassicalPseudodifferentialOperators (k : ℝ)}
  mul_mem' := fun ⟨k, hP⟩ ⟨l, hQ⟩ ↦
    ⟨k + l, SetLike.GradedMul.mul_mem (A := fun k : ℤ ↦
      sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
        (F := E) k) hP hQ⟩
  add_mem' := fun ⟨k, hP⟩ ⟨l, hQ⟩ ↦
    ⟨max k l, add_mem
      (monotone_sectionClassicalPseudodifferentialOperators_int (le_max_left k l) hP)
      (monotone_sectionClassicalPseudodifferentialOperators_int (le_max_right k l) hQ)⟩
  algebraMap_mem' c := ⟨0, by
    rw [Int.cast_zero, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)⟩

@[simp]
theorem mem_sectionClassicalPseudodifferentialAlgebra_iff
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} :
    P ∈ sectionClassicalPseudodifferentialAlgebra n M V E ↔
      ∃ k : ℤ, P ∈ sectionClassicalPseudodifferentialOperators (k : ℝ) :=
  Iff.rfl

/-- A classical pseudodifferential operator of integer order on a bundle lies in `Ψ^ℤ(E)`. -/
theorem mem_sectionClassicalPseudodifferentialAlgebra_of_mem {k : ℤ}
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators (k : ℝ)) :
    P ∈ sectionClassicalPseudodifferentialAlgebra n M V E :=
  ⟨k, hP⟩

/-- The underlying submodule of `Ψ^ℤ(E)` is the union `⨆ k : ℤ, Ψ^k(E)` of the filtration. -/
theorem toSubmodule_sectionClassicalPseudodifferentialAlgebra :
    Subalgebra.toSubmodule (sectionClassicalPseudodifferentialAlgebra n M V E) =
      ⨆ k : ℤ, sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E)
        (W := V) (F := E) k := by
  ext P
  rw [Subalgebra.mem_toSubmodule, mem_sectionClassicalPseudodifferentialAlgebra_iff,
    Submodule.mem_iSup_of_directed _
      monotone_sectionClassicalPseudodifferentialOperators_int.directed_le]

/-- The operators of order `-∞` on a bundle have every integer order, so they lie in
`Ψ^ℤ(E)`. -/
theorem
    mem_sectionClassicalPseudodifferentialAlgebra_of_mem_sectionSmoothingPseudodifferentialOperators
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    P ∈ sectionClassicalPseudodifferentialAlgebra n M V E :=
  ⟨0, sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    _ hP⟩

/-! ### The algebra of operators of all real orders -/

variable (n M V E) in
/-- The **algebra `Ψ^ℝ(E)` generated by the classical pseudodifferential operators of all real
orders** on the smooth sections of a bundle `E`. It is the range of the canonical map
`⨁ m, Ψ^m(E) → End Γ(E)`, so its elements are the finite sums of classical operators of arbitrary
real orders. Such a sum need not be a classical operator of a single order: classical expansions
descend in integer steps, so `Ψ^m'(E) ⊆ Ψ^m(E)` is only available when `m - m'` is a natural
number. -/
def sectionClassicalPseudodifferentialRealOrderAlgebra :
    Subalgebra ℂ (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :=
  (DirectSum.coeAlgHom (sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V)
    (E := E) (W := V) (F := E))).range

/-- The underlying submodule of `Ψ^ℝ(E)` is the sum `⨆ m : ℝ, Ψ^m(E)`. -/
theorem toSubmodule_sectionClassicalPseudodifferentialRealOrderAlgebra :
    Subalgebra.toSubmodule (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E) =
      ⨆ m : ℝ, sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E)
        (W := V) (F := E) m :=
  (Submodule.iSup_eq_toSubmodule_range _).symm

/-- An operator lies in `Ψ^ℝ(E)` exactly when it lies in the sum `⨆ m : ℝ, Ψ^m(E)`. -/
theorem mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} :
    P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E ↔
      P ∈ ⨆ m : ℝ, sectionClassicalPseudodifferentialOperators m := by
  rw [← Subalgebra.mem_toSubmodule,
    toSubmodule_sectionClassicalPseudodifferentialRealOrderAlgebra]

/-- A classical pseudodifferential operator of any real order on a bundle lies in `Ψ^ℝ(E)`. -/
theorem mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem {m : ℝ}
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E :=
  mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff.2 (Submodule.mem_iSup_of_mem m hP)

/-- The operators of integer order form a subalgebra of the operators of all real orders. -/
theorem sectionClassicalPseudodifferentialAlgebra_le_realOrderAlgebra :
    sectionClassicalPseudodifferentialAlgebra n M V E ≤
      sectionClassicalPseudodifferentialRealOrderAlgebra n M V E :=
  fun _ ⟨_, hP⟩ ↦ mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hP

/-- **Induction on operators of all real orders.** A property of the operators in `Ψ^ℝ(E)` which
holds for the classical operators of every order and is stable under sums holds on `Ψ^ℝ(E)`. -/
theorem sectionClassicalPseudodifferentialRealOrderAlgebra_induction
    {motive : ∀ P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E → Prop}
    (mem : ∀ (m : ℝ) (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators m),
      motive P (mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hP))
    (add : ∀ P Q hP hQ, motive P hP → motive Q hQ → motive (P + Q) (add_mem hP hQ))
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialRealOrderAlgebra n M V E) : motive P hP := by
  have h {Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} :=
    mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff (P := Q)
  exact Submodule.iSup_induction' _ (motive := fun Q hQ ↦ motive Q (h.2 hQ)) mem
    (mem 0 0 (zero_mem _)) (fun P Q hP hQ ↦ add P Q (h.2 hP) (h.2 hQ)) (h.1 hP)

/-! ### The full symbol algebra -/

variable (n M V E) in
/-- The **operators of order `-∞` on a bundle form a two-sided ideal** of the algebra `Ψ^ℝ(E)`
of classical pseudodifferential operators of all real orders: they absorb composition on either
side (`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_left`,
`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_right`). -/
def sectionSmoothingPseudodifferentialTwoSidedIdeal :
    TwoSidedIdeal (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E) :=
  TwoSidedIdeal.mk'
    {P | (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionSmoothingPseudodifferentialOperators}
    (zero_mem _) (fun hP hQ ↦ add_mem hP hQ) (fun hP ↦ neg_mem hP)
    (fun {P Q} hQ ↦ sectionClassicalPseudodifferentialRealOrderAlgebra_induction
      (motive := fun P _ ↦ P ∘ₗ Q.val ∈ sectionSmoothingPseudodifferentialOperators)
      (fun _ _ hP ↦ comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hP hQ)
      (fun P P' _ _ hP hP' ↦ by rw [LinearMap.add_comp]; exact add_mem hP hP') P.property)
    (fun {P Q} hP ↦ sectionClassicalPseudodifferentialRealOrderAlgebra_induction
      (motive := fun Q _ ↦ P.val ∘ₗ Q ∈ sectionSmoothingPseudodifferentialOperators)
      (fun _ _ hQ ↦ comp_mem_sectionSmoothingPseudodifferentialOperators_of_left hP hQ)
      (fun Q Q' _ _ hQ hQ' ↦ by rw [LinearMap.comp_add]; exact add_mem hQ hQ') Q.property)

@[simp]
theorem mem_sectionSmoothingPseudodifferentialTwoSidedIdeal_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    P ∈ sectionSmoothingPseudodifferentialTwoSidedIdeal n M V E ↔
      (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionSmoothingPseudodifferentialOperators :=
  TwoSidedIdeal.mem_mk' ..

variable (n M V E) in
/-- The **full symbol algebra** `Ψ^ℝ(E) / Ψ^{-∞}(E)` of a bundle `E`: the classical
pseudodifferential operators of all real orders on the smooth sections of `E` modulo the operators
of order `-∞`. -/
abbrev SectionClassicalFullSymbolAlgebra : Type _ :=
  (sectionSmoothingPseudodifferentialTwoSidedIdeal n M V E).ringCon.Quotient

variable (n M V E) in
/-- The **full symbol** of a classical pseudodifferential operator on a bundle:
its class modulo the operators of order `-∞`, as an algebra map from `Ψ^ℝ(E)` onto
`TauCeti.SectionClassicalFullSymbolAlgebra`. -/
def sectionClassicalFullSymbol :
    sectionClassicalPseudodifferentialRealOrderAlgebra n M V E →ₐ[ℂ]
      SectionClassicalFullSymbolAlgebra n M V E :=
  (sectionSmoothingPseudodifferentialTwoSidedIdeal n M V E).ringCon.mkₐ ℂ

/-- The full symbol of `P` is the class of `P` in the quotient `Ψ^ℝ(E) / Ψ^{-∞}(E)`. -/
theorem sectionClassicalFullSymbol_apply
    (P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E) :
    sectionClassicalFullSymbol n M V E P = (P : SectionClassicalFullSymbolAlgebra n M V E) :=
  (rfl)

theorem sectionClassicalFullSymbol_surjective :
    Function.Surjective (sectionClassicalFullSymbol n M V E) :=
  RingCon.mkₐ_surjective _

/-- **Two operators on a bundle have the same full symbol exactly when they differ by an operator
of order `-∞`.** -/
theorem sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff
    {P Q : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P = sectionClassicalFullSymbol n M V E Q ↔
      (P - Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [sectionClassicalFullSymbol, RingCon.mkₐ_apply, RingCon.mkₐ_apply, RingCon.eq,
    TwoSidedIdeal.rel_iff, mem_sectionSmoothingPseudodifferentialTwoSidedIdeal_iff,
    Subalgebra.coe_sub]

/-- **The full symbol of an operator on a bundle vanishes exactly when it has order `-∞`.** -/
theorem sectionClassicalFullSymbol_eq_zero_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P = 0 ↔
      (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [← map_zero (sectionClassicalFullSymbol n M V E),
    sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff, ZeroMemClass.coe_zero,
    sub_zero]

/-- **The full symbol of an operator on a bundle is `1` exactly when the operator differs from the
identity by an operator of order `-∞`.** -/
@[simp]
theorem sectionClassicalFullSymbol_eq_one_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P = 1 ↔
      (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [← map_one (sectionClassicalFullSymbol n M V E),
    sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff, Subalgebra.coe_one,
    Module.End.one_eq_id]

/-- For a submodule `S` of operators containing those of order `-∞`, the full symbol of `P` is the
full symbol of an operator in `S` exactly when `P ∈ S`. -/
theorem sectionClassicalFullSymbol_mem_map_comap_iff
    {S : Submodule ℂ (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)}
    (hS : sectionSmoothingPseudodifferentialOperators ≤ S)
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P ∈ (S.comap
      (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val.toLinearMap).map
        (sectionClassicalFullSymbol n M V E).toLinearMap ↔ P.val ∈ S :=
  SetLike.ext_iff.1 (Submodule.comap_map_eq_self
    (f := (sectionClassicalFullSymbol n M V E).toLinearMap)
    (p := S.comap (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val.toLinearMap)
    fun _ hQ ↦ hS (sectionClassicalFullSymbol_eq_zero_iff.1 hQ)) P

/-- **The principal symbol only depends on the full symbol.** If two operators in `Ψ^ℝ(E)` have the
same full symbol, they have the same principal symbol of every order `m`. -/
theorem sectionClassicalPrincipalSymbol_eq_of_sectionClassicalFullSymbol_eq {m : ℝ}
    {P Q : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E}
    (hPQ : sectionClassicalFullSymbol n M V E P = sectionClassicalFullSymbol n M V E Q) :
    sectionClassicalPrincipalSymbol m P.val = sectionClassicalPrincipalSymbol m Q.val := by
  ext x ξ : 2
  exact sectionClassicalPrincipalSymbol_eq_of_sub_mem_sub_one
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      _ (sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff.1 hPQ)) x ξ

/-- **The full symbol of a parametrix.** On a σ-compact manifold, an elliptic classical
pseudodifferential operator `P` of real order `m` on the smooth sections of `E` has a parametrix
`Q` of order `-m`, inverting `P` modulo operators of order `-∞`
(`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators`).
So the full symbols of `P` and `Q` are inverse to each other. -/
theorem IsSectionClassicalElliptic.exists_sectionClassicalFullSymbol_mul_eq_one
    [SigmaCompactSpace M] {m : ℝ} {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E}
    (hP : (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P.val) :
    ∃ Q : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E,
      (Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionClassicalPseudodifferentialOperators (-m) ∧
      sectionClassicalFullSymbol n M V E P * sectionClassicalFullSymbol n M V E Q = 1 ∧
      sectionClassicalFullSymbol n M V E Q * sectionClassicalFullSymbol n M V E P = 1 := by
  obtain ⟨Q, hQ, hPQ, hQP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  refine ⟨⟨Q, mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hQ⟩, hQ, ?_, ?_⟩ <;>
    rw [← map_mul, sectionClassicalFullSymbol_eq_one_iff, Subalgebra.coe_mul,
      Module.End.mul_eq_comp]
  exacts [hPQ, hQP]

/-- **Elliptic operators on a bundle are units of the full symbol algebra.** On a σ-compact
manifold, the full symbol of an elliptic classical pseudodifferential operator of real order on
the smooth sections of `E` is invertible, with inverse the full symbol of a parametrix. -/
theorem IsSectionClassicalElliptic.isUnit_sectionClassicalFullSymbol [SigmaCompactSpace M]
    {m : ℝ} {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E}
    (hP : (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P.val) :
    IsUnit (sectionClassicalFullSymbol n M V E P) :=
  let ⟨_, _, hPQ, hQP⟩ := hPe.exists_sectionClassicalFullSymbol_mul_eq_one hP
  isUnit_iff_exists.2 ⟨_, hPQ, hQP⟩

end TauCeti
