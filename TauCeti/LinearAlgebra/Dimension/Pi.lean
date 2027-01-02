/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.BigOperators.Finset.SDiff
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# The dimension of a finite product

Over a ring `R` with the strong rank condition (for instance a division ring), let
`M : J → Type*` be a finite family of free `R`-modules, each of which is either a line
(dimension `1`) or zero. Each `M j` is then finite
(`TauCeti.finite_of_finrank_eq_one_or_subsingleton`), so `Π j, M j` is finite
(`TauCeti.finite_pi_of_finrank_eq_one`) and has dimension the number of lines
(`TauCeti.finrank_pi_eq_card_of_finrank_eq_one`). This is the form in which Krull–Schmidt
multiplicities show up as dimensions over residue division rings.

Without freeness, the `finrank` of a finite product of finitely generated modules is still the sum
of those of the factors over any ring with the strong rank condition and the rank-nullity property,
for instance any domain (`Module.finrank_pi_of_hasRankNullity`).

Over a domain `R`, a finite product of nonzero ideals has rank the number of factors
(`Module.rank_pi_ideal`): it sits between `Rⁿ` and a copy of `Rⁿ` scaled into it. Hence so does
any module isomorphic to such a product (`Module.finrank_eq_card_of_linearEquiv_pi`); in particular
a nonzero ideal has rank one (`Ideal.finrank_eq_one_of_ne_bot`).

Over a semiring with the strong rank condition, `ι → R` has `finrank` equal to `Nat.card ι` for
every index type `ι` (`Module.finrank_fun_eq_nat_card`), both sides being `0` for infinite `ι`. More
generally, the functions `ι → M` to a free module `M` have `finrank` equal to `Nat.card ι` times
that of `M` (`Module.finrank_fun_eq_nat_card_mul`). For finsets `s ⊆ t ⊆ u`, the products of a
family of finite free modules over `u ∖ t` and over `t ∖ s` have `finrank`s adding up to that of
the product over `u ∖ s` (`Module.finrank_pi_sdiff_add_finrank_pi_sdiff`). For `s ⊆ t`, the
`finrank` of the product over `t ∖ s` plus the sum of the `finrank`s over `s` is the sum over `t`
(`Module.finrank_pi_sdiff_add_sum_finrank`).

Over a ring `F` with the strong rank condition, every submodule `U` of `X → F` (`X` finite)
contains a function vanishing outside a prescribed finset `S` whose support on `S` has size at
least `Module.finrank F U - (Nat.card X - S.card)`
(`Submodule.exists_mem_forall_notMem_apply_eq_zero_and_finrank_sub_le_card_filter_ne_zero`).
For arbitrary `X`, restriction to a finite set bounds the dimension from above when it detects
zero (`Submodule.finrank_le_card_of_forall_eq_zero`). For a finitely generated submodule,
interpolating all point indicators gives the reverse bound
(`Submodule.card_le_finrank_of_interpolation`).

Over a division ring `K`, an injective linear map into `ι → K` whose values vanish outside `s`,
from a space of dimension at least the number of elements of `s`, is onto the span of the
coordinate vectors indexed by `s` (`LinearMap.range_eq_spanSubset_of_injective`).
-/

public section

universe u

open Module (finrank)

namespace TauCeti

variable {R : Type*} [Semiring R] [StrongRankCondition R]

/-- A free line or a zero space is a finite module. -/
theorem finite_of_finrank_eq_one_or_subsingleton {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Free R N] (h : finrank R N = 1 ∨ Subsingleton N) : Module.Finite R N :=
  h.elim Module.finite_of_finrank_eq_succ fun _ => inferInstance

variable {J : Type*} [Finite J]
  (M : J → Type*) [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)] [∀ j, Module.Free R (M j)]
  (p : J → Prop)

/-- **A finite product of lines and zero spaces** is a finite module. -/
theorem finite_pi_of_finrank_eq_one (h₁ : ∀ j, p j → finrank R (M j) = 1)
    (h₀ : ∀ j, ¬p j → Subsingleton (M j)) : Module.Finite R (Π j, M j) :=
  have (j : J) := finite_of_finrank_eq_one_or_subsingleton ((em (p j)).imp (h₁ j) (h₀ j))
  inferInstance

/-- **A finite product of lines and zero spaces** has dimension the number of lines. -/
theorem finrank_pi_eq_card_of_finrank_eq_one (h₁ : ∀ j, p j → finrank R (M j) = 1)
    (h₀ : ∀ j, ¬p j → Subsingleton (M j)) :
    finrank R (Π j, M j) = Nat.card {j // p j} := by
  classical
  have := Fintype.ofFinite J
  have (j : J) := finite_of_finrank_eq_one_or_subsingleton ((em (p j)).imp (h₁ j) (h₀ j))
  have hdim (j : J) : finrank R (M j) = if p j then 1 else 0 := by
    split_ifs with h
    · exact h₁ j h
    · have := h₀ j h
      exact Module.finrank_zero_of_subsingleton
  rw [Module.finrank_pi_fintype]
  simp [hdim, Nat.card_eq_fintype_card, Fintype.card_subtype]

end TauCeti

/-- Over a ring with the strong rank condition and the rank-nullity property, for instance a domain,
the `finrank` of a finite product of finitely generated modules is the sum of the `finrank`s. The
modules need not be free, as they are in `Module.finrank_pi_fintype`. -/
theorem Module.finrank_pi_of_hasRankNullity {R ι : Type*} [Ring R] [StrongRankCondition R]
    [HasRankNullity.{u} R] [Fintype ι] {M : ι → Type u} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    finrank R (Π i, M i) = ∑ i, finrank R (M i) := by
  have key (n : ℕ) (N : Fin n → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
      [∀ i, Module.Finite R (N i)] : finrank R (Π i, N i) = ∑ i, finrank R (N i) := by
    induction n with
    | zero => exact finrank_zero_of_subsingleton
    | succ n ih =>
      rw [← (Fin.consLinearEquiv R N).finrank_eq, Fin.sum_univ_succ, ← ih fun i ↦ N i.succ]
      exact finrank_prod_of_hasRankNullity (rank_lt_aleph0 R _) (rank_lt_aleph0 R _)
  let e := Fintype.equivFin ι
  rw [(LinearEquiv.piCongrLeft' R M e).finrank_eq, key]
  exact e.symm.sum_comp fun i ↦ finrank R (M i)

/-- Over a semiring with the strong rank condition, the functions from `ι` to a free module `M` have
`finrank` equal to `Nat.card ι` times that of `M`, for any index type `ι`: for infinite `ι` both
sides are `0`. -/
theorem Module.finrank_fun_eq_nat_card_mul (R ι M : Type*) [Semiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] :
    Module.finrank R (ι → M) = Nat.card ι * Module.finrank R M := by
  classical
  rcases finite_or_infinite ι with _ | _
  · have := Fintype.ofFinite ι
    simp only [Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul, Cardinal.toNat_natCast,
      Cardinal.toNat_lift, Nat.card_eq_fintype_card]
  rw [Nat.card_eq_zero_of_infinite, zero_mul]
  cases subsingleton_or_nontrivial M
  · exact Module.finrank_zero_of_subsingleton
  · exact (Pi.linearIndependent_single (fun _ : ι ↦ Module.Free.chooseBasis R M)
      fun _ ↦ (Module.Free.chooseBasis R M).linearIndependent).finrank_eq_zero_of_infinite

/-- Over a semiring with the strong rank condition, `ι → R` has `finrank` equal to `Nat.card ι`,
for any index type `ι`: for infinite `ι` both sides take the value `0` of their conventions. This
is Mathlib's `Module.finrank_fintype_fun_eq_card` without the `Fintype ι` assumption. -/
theorem Module.finrank_fun_eq_nat_card (R ι : Type*) [Semiring R] [StrongRankCondition R] :
    Module.finrank R (ι → R) = Nat.card ι := by
  rw [Module.finrank_fun_eq_nat_card_mul, Module.finrank_self, mul_one]

/-- For finsets `s ⊆ t ⊆ u` and a family `M` of finite free modules over a semiring with the strong
rank condition, the `finrank`s of the products over `u ∖ t` and over `t ∖ s` add up to that of the
product over `u ∖ s`. -/
theorem Module.finrank_pi_sdiff_add_finrank_pi_sdiff {R ι : Type*} [Semiring R]
    [StrongRankCondition R] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    {s t u : Finset ι} (hst : s ⊆ t) (htu : t ⊆ u) :
    finrank R (∀ i : ↥(u \ t), M i) + finrank R (∀ i : ↥(t \ s), M i) =
      finrank R (∀ i : ↥(u \ s), M i) := by
  -- Both sides are sums of the `finrank`s of the factors, and `u ∖ s` is the disjoint union of
  -- `u ∖ t` and `t ∖ s`.
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_coe_sort (u \ t) fun i ↦ finrank R (M i),
    Finset.sum_coe_sort (t \ s) fun i ↦ finrank R (M i),
    Finset.sum_coe_sort (u \ s) fun i ↦ finrank R (M i), Finset.sum_sdiff_add_sum_sdiff htu hst]

/-- For finsets `s ⊆ t` and a family `M` of finite free modules over a semiring with the strong rank
condition, the `finrank` of the product over `t ∖ s` and the `finrank`s of the factors over `s` add
up to the sum of the `finrank`s of the factors over `t`. -/
theorem Module.finrank_pi_sdiff_add_sum_finrank {R ι : Type*} [Semiring R]
    [StrongRankCondition R] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    {s t : Finset ι} (hst : s ⊆ t) :
    finrank R (∀ i : ↥(t \ s), M i) + ∑ i ∈ s, finrank R (M i) = ∑ i ∈ t, finrank R (M i) := by
  rw [Module.finrank_pi_fintype, Finset.sum_coe_sort (t \ s) fun i ↦ finrank R (M i),
    Finset.sum_sdiff hst]

section Rank

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]

/-- A finite product of nonzero ideals of a domain has rank equal to the number of factors. -/
theorem Module.rank_pi_ideal {J : ι → Ideal R} (hJ : ∀ i, J i ≠ ⊥) :
    Module.rank R ((i : ι) → J i) = Fintype.card ι := by
  choose a ha ha0 using fun i ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hJ i)
  -- the inclusion into `Rⁿ`, and the scaling `v ↦ (vᵢ aᵢ)ᵢ` from `Rⁿ`
  let incl : ((i : ι) → J i) →ₗ[R] ι → R := LinearMap.pi fun i ↦ (J i).subtype ∘ₗ .proj i
  let scale : (ι → R) →ₗ[R] (i : ι) → J i :=
    LinearMap.pi fun i ↦ LinearMap.toSpanSingleton R (J i) ⟨a i, ha i⟩ ∘ₗ .proj i
  have hincl : Function.Injective incl := fun v w h ↦ funext fun i ↦
    Subtype.ext (congrFun h i)
  have hscale : Function.Injective scale := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ funext fun i ↦ ?_
    have := congrArg Subtype.val (congrFun hv i)
    simp [scale] at this
    exact this.resolve_right (ha0 i)
  apply le_antisymm
  · simpa [rank_fun'] using incl.lift_rank_le_of_injective hincl
  · simpa [rank_fun'] using scale.lift_rank_le_of_injective hscale

/-- A module isomorphic to a finite product of nonzero ideals of a domain has rank the number of
factors. -/
theorem Module.finrank_eq_card_of_linearEquiv_pi {M : Type*} [AddCommGroup M] [Module R M]
    {J : ι → Ideal R} (hJ : ∀ i, J i ≠ ⊥) (e : M ≃ₗ[R] (i : ι) → J i) :
    Module.finrank R M = Fintype.card ι := by
  rw [e.finrank_eq]
  exact Module.finrank_eq_of_rank_eq (Module.rank_pi_ideal hJ)

/-- A nonzero ideal of a domain has rank one. -/
theorem Ideal.finrank_eq_one_of_ne_bot {I : Ideal R} (hI : I ≠ ⊥) : Module.finrank R I = 1 :=
  Module.finrank_eq_card_of_linearEquiv_pi (J := fun _ : Unit ↦ I) (fun _ ↦ hI)
    (LinearEquiv.piUnique R fun _ : Unit ↦ I).symm

end Rank

namespace Submodule

open Finset

variable {X K : Type*} [Ring K] [StrongRankCondition K] (V : Submodule K (X → K)) {Y : Finset X}

/-- A function space determined by its values on a finite set has dimension at most the
size of that set. -/
theorem finrank_le_card_of_forall_eq_zero
    (h : ∀ f ∈ V, (∀ x ∈ Y, f x = 0) → f = 0) : Module.finrank K V ≤ #Y := by
  by_contra! hlt
  obtain ⟨v, hv, h₀⟩ := TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
    (fun x : Y ↦ (LinearMap.proj (R := K) x.val).comp V.subtype) (by simpa using hlt)
  exact hv (Subtype.ext (h v v.property fun x hx ↦ h₀ ⟨x, hx⟩))

/-- If each point indicator on a finite set extends to a member of a finitely generated
function space, its dimension is at least the size of that set. -/
theorem card_le_finrank_of_interpolation [DecidableEq X] [Module.Finite K V]
    (h : ∀ y ∈ Y, ∃ f ∈ V, ∀ x ∈ Y, f x = if x = y then 1 else 0) :
    #Y ≤ Module.finrank K V := by
  choose f hf he using fun y : Y ↦ h y y.property
  let v : Y → V := fun y ↦ ⟨f y, hf y⟩
  have hi : LinearIndependent K v := by
    refine .of_pairwise_dual_eq_zero_one v (fun y ↦ (LinearMap.proj (R := K) y.val).comp
      V.subtype) ?_ ?_
    · intro x y hxy
      exact (he y x x.property).trans (ite_eq_right (fun e ↦ hxy (Subtype.ext e)))
    · intro y
      exact (he y y y.property).trans (ite_eq_left rfl)
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank

end Submodule

section Support

open Finset

/-- For finite `X`, every submodule `U` of `X → F` over a ring `F` satisfying the strong rank
condition contains a function vanishing outside a prescribed finset `S` whose support inside `S`
has size at least `Module.finrank F U - (Nat.card X - S.card)`. -/
theorem Submodule.exists_mem_forall_notMem_apply_eq_zero_and_finrank_sub_le_card_filter_ne_zero
    {F X : Type*} [Ring F] [StrongRankCondition F] [Finite X] [DecidableEq F]
    (U : Submodule F (X → F)) (S : Finset X) :
    ∃ f ∈ U, (∀ x ∉ S, f x = 0) ∧
      Module.finrank F U - (Nat.card X - S.card) ≤ #{x ∈ S | f x ≠ 0} := by
  cases nonempty_fintype X
  classical
  let P (k : ℕ) : Prop := ∃ f ∈ U, (∀ x ∉ S, f x = 0) ∧ #{x ∈ S | f x ≠ 0} = k
  have h0 : P 0 := ⟨0, U.zero_mem, fun _ _ => rfl, by simp⟩
  obtain ⟨f, hfU, hfvan, hfk⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le S.card) h0
  refine ⟨f, hfU, hfvan, ?_⟩
  by_contra! hlt
  let supp : Finset X := S.filter fun x => f x ≠ 0
  let T : Finset X := supp ∪ Sᶜ
  have hTcard : Nat.card ↥T < Module.finrank F U := by
    have hdisj : Disjoint supp Sᶜ :=
      disjoint_compl_right.mono_left (Finset.filter_subset _ _)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hfk]
    omega
  obtain ⟨⟨g, hgU⟩, hgne, hgres⟩ :=
    TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
      (fun x : ↥T => (LinearMap.proj (R := F) x.val).comp U.subtype) hTcard
  have hgres' : ∀ x ∈ T, g x = 0 := fun x hx => by
    have h := hgres ⟨x, hx⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply] using h
  have hgvan : ∀ x ∉ S, g x = 0 := fun x hx =>
    hgres' x (Finset.mem_union_right _ (Finset.mem_compl.mpr hx))
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp fun h => hgne (Subtype.ext h)
  have hx₀S : x₀ ∈ S := by_contra fun h => hx₀ (hgvan x₀ h)
  have hx₀_not : x₀ ∉ supp := fun h => hx₀ (hgres' x₀ (Finset.mem_union_left _ h))
  have hsub : supp ⊂ S.filter fun x => (f + g) x ≠ 0 := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, Finset.mem_filter.mpr ⟨hx₀S, ?_⟩, hx₀_not⟩
      have hf0 : f x₀ = 0 := by simpa [supp, hx₀S] using hx₀_not
      simpa [hf0] using hx₀
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hfx⟩
      exact Finset.mem_filter.mpr
        ⟨hxS, by simpa [hgres' x (Finset.mem_union_left _ hx)] using hfx⟩
  have hle : #{x ∈ S | (f + g) x ≠ 0} ≤ Nat.findGreatest P S.card :=
    Nat.le_findGreatest (Finset.card_filter_le _ _)
      ⟨f + g, U.add_mem hfU hgU, fun x hx => by simp [hfvan x hx, hgvan x hx], rfl⟩
  rw [← hfk] at hle; exact (Finset.card_lt_card hsub).not_ge hle

/-- **An injective map into a coordinate span of small dimension is onto it.** If the values of an
injective linear map `L : V → (ι → K)` vanish outside `s`, and `V` has dimension at least the
number of elements of `s`, then the range of `L` is the span `Pi.spanSubset K s` of the
coordinate vectors indexed by `s`. -/
theorem LinearMap.range_eq_spanSubset_of_injective {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Finite ι] {s : Set ι} (L : V →ₗ[K] ι → K)
    (hL : Function.Injective L) (hLs : ∀ v, ∀ i ∉ s, L v i = 0) (hs : s.ncard ≤ finrank K V) :
    LinearMap.range L = Pi.spanSubset K s := by
  have hle : LinearMap.range L ≤ Pi.spanSubset K s := by
    rintro _ ⟨v, rfl⟩
    exact Pi.mem_spanSubset_iff.2 (hLs v)
  have : FiniteDimensional K V := .of_injective L hL
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rwa [Pi.dim_spanSubset, LinearMap.finrank_range_of_inj hL]

end Support
