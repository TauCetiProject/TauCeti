/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Multiplicity
import TauCeti.LinearAlgebra.Charpoly.Degree

/-!
# Expansion of Brauer characters by Jordan–Hölder multiplicities

For every finite-dimensional representation `ρ` and every finite family `σ` of pairwise
inequivalent representations that represents every irreducible representation in the
universe of `ρ`,

`ρ.brauerCharacter p τ = ∑ i, [ρ : S i] • (σ i).brauerCharacter p τ`,

the character-theoretic form of the equality of classes `[ρ] = ∑ i, [ρ : S i] [S i]` in
`G₀(k[G])`. The expansion needs no irreducibility hypothesis on the family `σ`: pairwise
inequivalence (`hpair`) and completeness (`hcomp`) suffice, since a member of the family
that occurs in `ρ` is forced to be irreducible by completeness itself.

## Main results

* `Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity`: the expansion of a
  Brauer character in the irreducible Brauer characters by Jordan–Hölder multiplicities.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, §10.1, Proposition 10.1.3(5).
-/

public section

open MonoidAlgebra Module

namespace Representation

universe u_1 u_2

section Expansion

variable {k L : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] {G : Type*} [Monoid G]
  [Finite G] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {V : Type u_1} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V} {I : Type*} [Fintype I] {W : I → Type u_2}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
  {σ : ∀ i, Representation k G (W i)} [∀ i, (σ i).IsIrreducible]

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- The expansion holds when the underlying space is a subsingleton: the Brauer character
vanishes because the representation is zero, and every term of the sum vanishes because
every Jordan–Hölder multiplicity is zero. -/
private theorem brauerCharacter_eq_sum_of_subsingleton [hsubV : Subsingleton V]
    (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  -- `ρ.asModule` is definitionally the type `V` itself (only the module structure
  -- differs), so the subsingleton hypothesis on `V` serves as one on `ρ.asModule`.
  have : Subsingleton ρ.asModule := hsubV
  have hsum0 : (∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
      (σ i).asModule : L) * (σ i).brauerCharacter p τ g) = 0 := by
    simp [TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton]
  rw [hsum0]
  by_cases hg : p.Coprime (orderOf g)
  · rw [Representation.brauerCharacter_of_coprime p τ ρ hg,
      LinearMap.charpoly_eq_one_of_subsingleton, Polynomial.roots_one]
    simp
  · exact Representation.brauerCharacter_of_not_coprime p τ ρ hg

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- The expansion holds when `ρ.asModule` is simple: completeness supplies an equivalent

irreducible `σ i₀`, the multiplicity is one at `i₀` and zero elsewhere, and the Brauer
characters of equivalent representations agree. -/
private theorem brauerCharacter_eq_sum_of_isSimpleModule
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W' : Type u_1) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : Representation k G W'), τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    [hsimple : IsSimpleModule (MonoidAlgebra k G) ρ.asModule] (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  classical
  obtain ⟨i₀, ⟨φ⟩⟩ := hcomp V ρ
    ((Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr hsimple)
  have hφ : ρ.asModule ≃ₗ[MonoidAlgebra k G] (σ i₀).asModule :=
    TauCeti.Representation.asModuleLinearEquivOfEquiv φ
  have hchar : ρ.brauerCharacter p τ g =
      (σ i₀).brauerCharacter p τ g := congrFun (φ.brauerCharacter_eq p τ) g
  have hmult : ∀ i, TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
      (σ i).asModule = if i = i₀ then 1 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ hφ
    · simp only [hi, ite_false]
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
        _ ⟨fun e ↦ (hpair hi).elim
          (TauCeti.Representation.equivOfAsModuleLinearEquiv (e.symm.trans hφ))⟩
  rw [hchar, Finset.sum_eq_single i₀]
  · simp [hmult]
  · intro i _ hi
    simp [hmult, hi]
  · simp

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- The expansion holds in the remaining case of the induction: `ρ.asModule` is neither a
subsingleton nor simple, so nonsimplicity supplies a subrepresentation strictly between `⊥`
and `⊤` — `⊥` does not cover `⊤` in `Subrepresentation ρ`, since a cover would make the
submodule lattice of `ρ.asModule` a simple order, read across
`Subrepresentation.subrepresentationSubmoduleOrderIso` — and the expansion for `ρ` assembles
from the expansions of that subrepresentation and of the quotient representation. -/
private theorem brauerCharacter_eq_sum_of_not_subsingleton_of_not_isSimpleModule
    (n : ℕ) (g : G)
    (ih : ∀ {V' : Type u_1} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
      {ρ' : Representation k G V'}, Module.finrank k V' ≤ n →
      ρ'.brauerCharacter p τ g =
        ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ'.asModule
          (σ i).asModule : L) * (σ i).brauerCharacter p τ g)
    (hfin : Module.finrank k V ≤ n + 1) (hsub : ¬ Subsingleton V)
    (hsimple : ¬ IsSimpleModule (MonoidAlgebra k G) ρ.asModule) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  have hnotcov : ¬ (⊥ : Subrepresentation ρ) ⋖ ⊤ := fun hcov ↦ hsimple
    ((isSimpleModule_iff (MonoidAlgebra k G) ρ.asModule).mpr
      ((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isSimpleOrder_iff.mp
        (isSimpleOrder_iff_isAtom_top.mpr (bot_covBy_iff.mp hcov))))
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨U, hUbot, hUtop⟩ := (not_covBy_iff bot_lt_top).mp hnotcov
  have hchar : ρ.brauerCharacter p τ g = U.toRepresentation.brauerCharacter p τ g +
      U.quotient.brauerCharacter p τ g := by
    rw [Subrepresentation.toRepresentation_eq_subrepresentation]
    exact _root_.Representation.brauerCharacter_eq_subrepresentation_add_quotient p τ ρ
      U.toSubmodule (fun x _ hv ↦ U.apply_mem_toSubmodule x hv) g
  have hsumV := Submodule.finrank_quotient_add_finrank U.toSubmodule
  have hpos_sub : 0 < Module.finrank k U.toSubmodule := by
    have h := (Subrepresentation.toSubmodule_lt_toSubmodule (ρ₁ := ⊥) (ρ₂ := U)).mpr hUbot
    rw [Subrepresentation.toSubmodule_bot] at h
    exact Submodule.one_le_finrank_iff.mpr h.ne'
  have hUltU : U.toSubmodule < ⊤ := by
    have h := (Subrepresentation.toSubmodule_lt_toSubmodule (ρ₁ := U) (ρ₂ := ⊤)).mpr hUtop
    rwa [Subrepresentation.toSubmodule_top] at h
  have hpos_quot : 0 < Module.finrank k (V ⧸ U.toSubmodule) := by
    have hlt' := Submodule.finrank_lt (lt_top_iff_ne_top.mp hUltU)
    omega
  have hfin_sub : Module.finrank k U.toRepresentation.asModule ≤ n := by
    have h3 := U.toRepresentation.asModuleEquiv.finrank_eq
    omega
  have hfin_quot : Module.finrank k U.quotient.asModule ≤ n := by
    have h4 := U.quotient.asModuleEquiv.finrank_eq
    omega
  have ih1 := ih (ρ' := U.toRepresentation) hfin_sub
  have ih2 := ih (ρ' := U.quotient) hfin_quot
  have hadd : ∀ i, TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
      (σ i).asModule = TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G)
        U.toRepresentation.asModule (σ i).asModule + TauCeti.jordanHolderMultiplicity
        (MonoidAlgebra k G) U.quotient.asModule (σ i).asModule := fun i ↦
    Subrepresentation.jordanHolderMultiplicity_eq_toRepresentation_add_quotient (σ := U)
  rw [hchar, ih1, ih2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hadd i]; push_cast; ring

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- Auxiliary form of `brauerCharacter_eq_sum_jordanHolderMultiplicity`: the Brauer character
of any representation whose underlying space has finite rank at most `n`, expanded in the
irreducible Brauer characters by Jordan–Hölder multiplicities, under the same pairwise
inequivalence (`hpair`) and completeness (`hcomp`) hypotheses on the family `σ`. No
irreducibility hypothesis on the members of `σ` is assumed: the section's irreducibility
instance is omitted, here as in the three case lemmas. -/
private theorem brauerCharacter_eq_sum_jordanHolderMultiplicity_aux
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W' : Type u_1) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : Representation k G W'), τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    (n : ℕ) (hfin : Module.finrank k V ≤ n) (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
  classical
  induction n generalizing V ρ with
  | zero =>
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hfin)
    exact brauerCharacter_eq_sum_of_subsingleton p τ (hsubV := hsub) g
  | succ n ih =>
    by_cases hsub : Subsingleton V
    · exact brauerCharacter_eq_sum_of_subsingleton p τ (hsubV := hsub) g
    by_cases hsimple : IsSimpleModule (MonoidAlgebra k G) ρ.asModule
    · exact brauerCharacter_eq_sum_of_isSimpleModule p τ hpair hcomp (hsimple := hsimple) g
    · exact brauerCharacter_eq_sum_of_not_subsingleton_of_not_isSimpleModule p τ n g ih hfin
        hsub hsimple

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- **Expansion of a Brauer character in the irreducible Brauer characters**
(Webb, Proposition 10.1.3(5)). For every finite-dimensional representation `ρ`, the Brauer
character of `ρ` is the sum over the family `σ` of the Jordan–Hölder multiplicity of
`(σ i).asModule` in `ρ.asModule`, times the Brauer character of `σ i`. No irreducibility
hypothesis on the members of the family is needed: its hypotheses are pairwise
inequivalence (`hpair`) and completeness (`hcomp`: every irreducible representation in
the universe of `ρ` is equivalent to some `σ i`) — a member that occurs in `ρ.asModule`
is then forced to be irreducible by completeness itself.
The sum runs over the whole family; a member that does not occur in `ρ.asModule` has
multiplicity zero and contributes nothing. This is the character-theoretic form of the
equality of classes `[ρ] = ∑ i, [ρ : S i] [S i]` in `G₀(k[G])`. -/
theorem brauerCharacter_eq_sum_jordanHolderMultiplicity
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W' : Type u_1) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : Representation k G W'), τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g :=
  brauerCharacter_eq_sum_jordanHolderMultiplicity_aux p τ hpair hcomp (Module.finrank k V)
    le_rfl g

end Expansion

end Representation
