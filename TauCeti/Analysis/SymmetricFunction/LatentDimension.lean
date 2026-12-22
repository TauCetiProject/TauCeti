/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Dimension.RealRat
import TauCeti.LinearAlgebra.LinearIndependent.Multiset
import TauCeti.Order.ConditionallyCompletePartialOrder.Indexed
import TauCeti.Topology.Order.FiniteFamily

/-!
# The latent dimension of a sum decomposition of the maximum

A *sum decomposition* of a function `f` of `M` real numbers is a pair of maps `φ : ℝ → F` and
`ρ : F → ℝ` with `f x = ρ (∑ i, φ (x i))` for every `x : Fin M → ℝ`; the space `F` is the
*latent space*. By `TauCeti.invariant_iff_exists_continuous_comp_powerSum`, every continuous
permutation-invariant function of `M` reals has such a decomposition with latent space `ℝ^M` and
both maps continuous. This file shows that `M` latent dimensions are also necessary: if the
maximum of `M` reals is `ρ (∑ i, φ (x i))` with `φ` continuous and `F` a finite-dimensional real
normed space, then `M ≤ finrank ℝ F`, whatever the map `ρ` is.

The latent sum `x ↦ ∑ i, φ (x i)` must then be injective on nondecreasing tuples
(`TauCeti.injOn_sum_of_iSup_eq`), for any `φ`. This holds more generally for tuples indexed by a
finite linear order with entries in a codirected conditionally complete partial order, whenever
their supremum factors through the latent sum in a right-cancellative additive commutative
monoid. If two nondecreasing tuples have the same latent sum and agree after position `j`,
replacing all their entries after `j` by one common lower bound of `x j` and `y j` keeps the
latent sums equal, and turns `x j` and `y j` into the two maxima.
The strictly increasing tuples form a nonempty open subset of `ℝ^M`, so invariance of dimension
(`IsOpen.finrank_le_of_continuousOn_of_injOn`) bounds `M` once `φ` is continuous. The bound holds
for families of reals indexed by any finite type, ordered along an enumeration.

The continuity of `φ` cannot be dropped. If `φ : α → E` is linearly independent over a semiring
of characteristic zero, the latent sum of a finite family determines its multiset of values, so
every permutation-invariant function of the family factors through the latent sum
(`LinearIndependent.invariant_iff_exists_comp_sum`). An injection of `ℝ` into a Hamel basis of
`ℝ` over `ℚ` is such a map `φ : ℝ → ℝ`, so the maximum of any number of reals factors through one
latent dimension (`TauCeti.exists_sum_decomposition_iSup`).

## Main results

* `TauCeti.injOn_sum_of_iSup_eq`: if the supremum of tuples indexed by a finite linear order, with
  entries in a codirected conditionally complete partial order, factors through the latent sum in a
  right-cancellative additive commutative monoid, the latent sum is injective on monotone tuples.
* `Continuous.le_finrank_of_iSup_eq`: if the maximum of a family of reals indexed by a finite type
  `ι` factors through the latent sum of a continuous `φ : ℝ → F`, then
  `Fintype.card ι ≤ finrank ℝ F`.
* `TauCeti.not_exists_sum_decomposition_iSup`: if `N < M`, the maximum of `M` reals is not
  `ρ (∑ i, φ (x i))` for any continuous `φ : ℝ → ℝ^N` and any `ρ`.
* `LinearIndependent.invariant_iff_exists_comp_sum`: a function of finite families is
  permutation-invariant if and only if it factors through the latent sum of a linearly
  independent `φ`.
* `TauCeti.exists_sum_decomposition_iSup`: for one (necessarily discontinuous) `φ : ℝ → ℝ`, the
  maximum of every finite family of reals factors through its latent sum.

## References

* E. Wagstaff, F. B. Fuchs, M. Engelcke, I. Posner, M. A. Osborne, *On the limitations of
  representing functions on sets*, ICML 2019,
  [arXiv:1901.09006v2](https://arxiv.org/abs/1901.09006v2), Theorem 4.1 and Lemma 4.2.
  Theorem 4.1 concerns functions of `M` reals, with the maximum as its witness, and rules out
  decompositions through `ℝ^N`, `N < M`, in which both `φ` and `ρ` are continuous.
  `TauCeti.not_exists_sum_decomposition_iSup` strengthens it by allowing any `ρ`. Lemma 4.2,
  the injectivity step of its proof, assumes the decomposition on sets of every size;
  `TauCeti.injOn_sum_of_iSup_eq` uses the decomposition on `M` points only.
-/

public section

open Module

namespace TauCeti

section Injective

/-- Let `ι` be a finite linear order, `α` a codirected conditionally complete partial order and
`E` a right-cancellative additive commutative monoid. If the supremum of every tuple `x : ι → α`
factors through its latent sum, as `⨆ i, x i = ρ (∑ i, φ (x i))`, then the latent sum
`x ↦ ∑ i, φ (x i)` is injective on the monotone tuples. Neither `φ` nor `ρ` need be continuous. -/
theorem injOn_sum_of_iSup_eq {ι α E : Type*} [Fintype ι] [LinearOrder ι]
    [ConditionallyCompletePartialOrderSup α] [IsCodirectedOrder α] [AddCommMonoid E]
    [IsRightCancelAdd E] {φ : α → E} {ρ : E → α} (h : ∀ x : ι → α, ⨆ i, x i = ρ (∑ i, φ (x i))) :
    {x : ι → α | Monotone x}.InjOn fun x ↦ ∑ i, φ (x i) := by
  intro x hx y hy hxy
  replace hxy : ∑ i, φ (x i) = ∑ i, φ (y i) := hxy
  funext j
  -- Downward induction on `j`: the tuples already agree at every position after `j`.
  induction j using WellFoundedGT.induction with | _ j ih
  -- Cancelling the equal terms after `j` leaves equal sums over the positions up to `j`.
  have htail : ∑ i with ¬i ≤ j, φ (x i) = ∑ i with ¬i ≤ j, φ (y i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [ih i (not_le.1 (Finset.mem_filter.1 hi).2)]
  have hhead : ∑ i with i ≤ j, φ (x i) = ∑ i with i ≤ j, φ (y i) := by
    refine add_right_cancel (b := ∑ i with ¬i ≤ j, φ (x i)) ?_
    rwa [Finset.sum_filter_add_sum_filter_not, htail, Finset.sum_filter_add_sum_filter_not]
  -- Replacing the entries after `j` by a common lower bound `t` of `x j` and `y j` keeps the
  -- latent sums equal, and turns `x j` and `y j` into the maxima.
  obtain ⟨t, htx, hty⟩ := exists_le_le (x j) (y j)
  calc x j = ⨆ i, (if i ≤ j then x i else t) := (hx.ciSup_ite_le_eq htx).symm
    _ = ⨆ i, (if i ≤ j then y i else t) := by
      rw [h, h, Finset.sum_apply_ite, Finset.sum_apply_ite, hhead]
    _ = y j := hy.ciSup_ite_le_eq hty

end Injective

section Dimension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {M : ℕ}

/-- **The latent dimension is at least the number of points.** If the maximum of a finite family
of reals indexed by `ι` is `ρ (∑ i, φ (x i))` for every family `x`, with `φ : ℝ → F` continuous
into a finite-dimensional real normed space and `ρ : F → ℝ` arbitrary, then
`Fintype.card ι ≤ finrank ℝ F`. -/
theorem _root_.Continuous.le_finrank_of_iSup_eq {ι : Type*} [Fintype ι] {φ : ℝ → F}
    (hφ : Continuous φ) {ρ : F → ℝ} (h : ∀ x : ι → ℝ, ⨆ i, x i = ρ (∑ i, φ (x i))) :
    Fintype.card ι ≤ finrank ℝ F := by
  -- Order `ι` along an enumeration, making it a finite linear order.
  let e := Fintype.equivFin ι
  let : LinearOrder ι := LinearOrder.lift' e e.injective
  -- The strictly increasing real families are the strictly decreasing families in `ℝᵒᵈ`.
  have hU : IsOpen {x : ι → ℝ | StrictMono x} := isOpen_setOf_strictAnti (Y := ℝᵒᵈ)
  simpa using hU.finrank_le_of_continuousOn_of_injOn
    ⟨fun i ↦ ((e i : ℕ) : ℝ), fun _ _ hij ↦ Nat.cast_lt.2 hij⟩
    (by fun_prop : Continuous fun x : ι → ℝ ↦ ∑ i, φ (x i)).continuousOn
    ((injOn_sum_of_iSup_eq h).mono fun _ hx ↦ hx.monotone)

/-- **A strengthening of Wagstaff–Fuchs–Engelcke–Posner–Osborne, Theorem 4.1**, which assumes
`ρ` continuous. If `N < M`, the maximum of `M` reals is not `ρ (∑ i, φ (x i))` for any continuous
`φ : ℝ → ℝ^N` and any map `ρ : ℝ^N → ℝ`, continuous or not. -/
theorem not_exists_sum_decomposition_iSup {N : ℕ} (hNM : N < M) :
    ¬∃ (φ : ℝ → Fin N → ℝ) (ρ : (Fin N → ℝ) → ℝ), Continuous φ ∧
      ∀ x : Fin M → ℝ, ⨆ i, x i = ρ (∑ i, φ (x i)) := by
  rintro ⟨φ, ρ, hφ, h⟩
  have := hφ.le_finrank_of_iSup_eq h
  rw [finrank_fin_fun, Fintype.card_fin] at this
  omega

end Dimension

section Discontinuous

/-- **Sum decomposition through a linearly independent family.** Let `φ : α → E` be linearly
independent over a semiring of characteristic zero, and `f` a function of the finite families
`x : ι → α`. Then `f` is invariant under permuting the indices if and only if
`f x = ρ (∑ i, φ (x i))` for a map `ρ : E → Y`, with no condition on `ρ`. -/
theorem _root_.LinearIndependent.invariant_iff_exists_comp_sum {ι α R E Y : Type*} [Fintype ι]
    [Semiring R] [CharZero R] [AddCommMonoid E] [Module R E] [Nonempty Y] {φ : α → E}
    (hφ : LinearIndependent R φ) {f : (ι → α) → Y} :
    (∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x) ↔
      ∃ ρ : E → Y, ∀ x, f x = ρ (∑ i, φ (x i)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨ρ, hρ⟩ σ x ↦ by
    simp only [hρ, Function.comp_apply, Equiv.sum_comp σ fun i ↦ φ (x i)]⟩
  -- The latent sum determines the multiset of values of `x`, hence `x` up to a permutation.
  have hfac : f.FactorsThrough fun x : ι → α ↦ ∑ i, φ (x i) := by
    intro x y hxy
    have hmap : Finset.univ.val.map x = Finset.univ.val.map y := by
      refine hφ.injective_multiset_map_sum ?_
      simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hxy
    obtain ⟨σ, rfl⟩ := Function.exists_perm_of_map_univ_eq hmap
    exact hf σ y
  exact ⟨Function.extend _ f fun _ ↦ Classical.arbitrary Y, fun x ↦
    (hfac.extend_apply _ x).symm⟩

/-- **The continuity of `φ` cannot be dropped** from `TauCeti.not_exists_sum_decomposition_iSup`.
There is one map `φ : ℝ → ℝ` such that for every finite index type `ι` the maximum of the families
`x : ι → ℝ` is `ρ (∑ i, φ (x i))` for some `ρ : ℝ → ℝ`; for instance an injection of `ℝ` into a
Hamel basis of `ℝ` over `ℚ`. So one latent dimension suffices for the maximum of any number of
reals, while by `Continuous.le_finrank_of_iSup_eq` a continuous `φ` needs as many latent
dimensions as there are points. -/
theorem exists_sum_decomposition_iSup :
    ∃ φ : ℝ → ℝ, ∀ (ι : Type*) [Fintype ι], ∃ ρ : ℝ → ℝ, ∀ x : ι → ℝ,
      ⨆ i, x i = ρ (∑ i, φ (x i)) := by
  obtain ⟨φ, hφ⟩ := Real.exists_linearIndependent_rat
  exact ⟨φ, fun ι _ ↦ hφ.invariant_iff_exists_comp_sum.1 fun σ x ↦ σ.surjective.iSup_comp x⟩

end Discontinuous

end TauCeti
