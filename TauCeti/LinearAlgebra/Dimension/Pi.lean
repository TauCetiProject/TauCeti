/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.RankNullity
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

Over a domain `R`, a finite product of nonzero ideals has rank the number of factors
(`Module.rank_pi_ideal`): it sits between `Rⁿ` and a copy of `Rⁿ` scaled into it. Hence so does
any module isomorphic to such a product (`Module.finrank_eq_card_of_linearEquiv_pi`); in particular
a nonzero ideal has rank one (`Ideal.finrank_eq_one_of_ne_bot`).

Over a semiring with the strong rank condition, `ι → R` has `finrank` equal to `Nat.card ι` for
every index type `ι` (`Module.finrank_fun_eq_nat_card`), both sides being `0` for infinite `ι`.

Over a ring `F` with the strong rank condition, every submodule `U` of `X → F` (`X` finite)
contains a function whose support has size at least `Module.finrank F U`
(`Submodule.exists_finrank_le_card_filter_ne_zero`). Over a division ring `F`, `U` contains a
function vanishing outside a prescribed finset `S` whose support on `S` has size at least
`Module.finrank F U - #Sᶜ` (`Submodule.exists_eq_zero_of_notMem_and_finrank_sub_le_card_filter`).
-/

public section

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

/-- Over a semiring with the strong rank condition, `ι → R` has `finrank` equal to `Nat.card ι`,
for any index type `ι`: for infinite `ι` both sides take the value `0` of their conventions. This
is Mathlib's `Module.finrank_fintype_fun_eq_card` without the `Fintype ι` assumption. -/
theorem Module.finrank_fun_eq_nat_card (R ι : Type*) [Semiring R] [StrongRankCondition R] :
    Module.finrank R (ι → R) = Nat.card ι := by
  classical
  rcases finite_or_infinite ι with _ | _
  · have := Fintype.ofFinite ι
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  · rw [(Pi.linearIndependent_single_one ι R).finrank_eq_zero_of_infinite,
      Nat.card_eq_zero_of_infinite]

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

section Support

open Finset

/-- Every submodule `U` of `X → F` over a ring with the strong rank condition contains a function
whose support has cardinality at least `Module.finrank F U`. -/
theorem Submodule.exists_finrank_le_card_filter_ne_zero {F X : Type*} [Ring F]
    [StrongRankCondition F] [Fintype X] [DecidableEq F] (U : Submodule F (X → F)) :
    ∃ f ∈ U, Module.finrank F U ≤ #{x : X | f x ≠ 0} := by
  classical
  let ks : Finset ℕ := (Finset.range (Fintype.card X + 1)).filter
    fun k => ∃ f ∈ U, #{x : X | f x ≠ 0} = k
  have hkne : ks.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    ⟨0, U.zero_mem, by simp⟩⟩⟩
  obtain ⟨f, hfU, hfk⟩ := (Finset.mem_filter.mp (ks.max'_mem hkne)).2
  refine ⟨f, hfU, ?_⟩
  by_contra! hlt
  let S : Finset X := Finset.univ.filter fun x => f x ≠ 0
  obtain ⟨⟨g, hgU⟩, hgne, hgres⟩ :=
    TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
      (fun x : ↥S => (LinearMap.proj (R := F) x.val).comp U.subtype)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hlt)
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp fun h => hgne (Subtype.ext h)
  have hgres' : ∀ x ∈ S, g x = 0 := fun x hx => by
    simpa [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply] using
      hgres ⟨x, hx⟩
  have hx₀_not : x₀ ∉ S := fun h => hx₀ (hgres' x₀ h)
  have hsub : S ⊂ Finset.univ.filter fun x => (f + g) x ≠ 0 := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx₀_not⟩
      have hf0 : f x₀ = 0 := by simpa [S] using hx₀_not
      simpa [hf0] using hx₀
    · intro x hx
      have hfx : f x ≠ 0 := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hgres' x hx] using hfx
  have hle : #{x : X | (f + g) x ≠ 0} ≤ ks.max' hkne := Finset.le_max' _ _ <|
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ))),
      ⟨f + g, U.add_mem hfU hgU, rfl⟩⟩
  exact (Finset.card_lt_card hsub).not_ge (by rw [hfk]; exact hle)

/-- Every submodule `U` of `X → F` over a division ring contains a function vanishing outside a
prescribed finset `S` whose support inside `S` has size at least `Module.finrank F U - #Sᶜ`. -/
theorem Submodule.exists_eq_zero_of_notMem_and_finrank_sub_le_card_filter {F X : Type*}
    [DivisionRing F] [Fintype X] [DecidableEq X] [DecidableEq F]
    (U : Submodule F (X → F)) (S : Finset X) :
    ∃ f ∈ U, (∀ x ∉ S, f x = 0) ∧
      Module.finrank F U - Sᶜ.card ≤ #{x ∈ S | f x ≠ 0} := by
  classical
  let f : (X → F) →ₗ[F] (↥Sᶜ → F) := LinearMap.funLeft F F (Subtype.val : ↥Sᶜ → X)
  have hdim := f.finrank_map_add_finrank_inf_ker U
  have hmap : Module.finrank F (U.map f) ≤ Sᶜ.card :=
    (Submodule.finrank_le _).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
  obtain ⟨g, hg, hsupp⟩ :=
    Submodule.exists_finrank_le_card_filter_ne_zero (U ⊓ LinearMap.ker f)
  rcases hg with ⟨hgU, hgker⟩
  have hvan : ∀ x ∉ S, g x = 0 := fun x hx => by
    have h0 := congr_fun (LinearMap.mem_ker.mp hgker) ⟨x, Finset.mem_compl.mpr hx⟩
    rwa [LinearMap.funLeft_apply] at h0
  have hsub : Finset.univ.filter (fun x => g x ≠ 0) ⊆ S.filter fun x => g x ≠ 0 :=
    fun x hx => Finset.mem_filter.mpr
      ⟨by_contra fun h => (Finset.mem_filter.mp hx).2 (hvan x h), (Finset.mem_filter.mp hx).2⟩
  refine ⟨g, hgU, hvan, ?_⟩
  have hle : Module.finrank F U - Sᶜ.card ≤ Module.finrank F ↥(U ⊓ LinearMap.ker f) := by omega
  exact hle.trans (hsupp.trans (Finset.card_le_card hsub))

end Support
