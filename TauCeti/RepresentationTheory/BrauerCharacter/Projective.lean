/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Projective characters

Let `k` be an algebraically closed field of characteristic `p`, `G` a finite group, and `τ` a
group isomorphism of the `m`-th roots of unity of `k` with those of a field `L` of
characteristic zero. The **projective character** of a projective `k[G]`-module is its Brauer
character: for the projective cover `P_φ` of a simple module `S_φ` this is the function `Φ_φ`
of Webb's §9.5 and §10.2 — under the admissibility condition that the order of every
`p`-regular element divides `m`.
Under that condition, for a lift of `P_φ` to a `p`-modular system whose comparison of roots
of unity is the one fixed by `τ`, the ordinary character of the lift agrees with the Brauer
character of `P_φ` on the `p`-regular elements
(`Representation.brauerCharacter_baseChange_eq_character`), both vanish off them, and the
values at the `p`-regular elements are sums of roots of unity of `L` with no truncation
(`Representation.exists_brauerCharacter_eq_sum`, applied through
`TauCeti.projectiveCharacter_def`). For inadmissible `m` the same formula still defines a
function, but eigenvalues outside the `m`-th roots of unity are truncated by the lift along
`τ`, and the identification with ordinary characters of lifts can fail.

The main result is the expansion of a Brauer character in the irreducible Brauer characters by
Jordan–Hölder multiplicities: for every finite-dimensional representation `ρ` and every finite
family `σ` of pairwise inequivalent irreducible representations that represents every
irreducible representation in the universe of `ρ`,

`ρ.brauerCharacter p τ = ∑ i, [ρ : S i] • (σ i).brauerCharacter p τ`,

the character-theoretic form of the equality of classes `[ρ] = ∑ i, [ρ : S i] [S i]` in
`G₀(k[G])`. Applied to a projective cover it gives `Φ_φ = ∑_ψ C_{ψφ} φ_ψ`, the expansion of the
projective characters in the irreducible Brauer characters by the entries of the Cartan matrix.
This is the `p`-regular shadow of the identity `Φ_φ = ∑_χ d_{χφ} χ` over a `p`-modular system:
restricting it to the `p`-regular elements and expanding each ordinary character there gives the
Cartan entries `∑_χ d_{χφ} d_{χψ} = (Dᵀ D)_{ψφ}` — this reading of the entries as a product
`Dᵀ D` is for families indexed so that `P j` is the projective cover of `S j` for each `j`;
for independently ordered families it holds after the corresponding reindexing of the columns.

## Main definitions

* `TauCeti.projectiveCharacter`: the projective character `Φ` of a finite projective
  `k[G]`-module, as a function `G → L`.

## Main results

* `Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity`: the expansion of a Brauer
  character in the irreducible Brauer characters by Jordan–Hölder multiplicities.
* `TauCeti.projectiveCharacter_eq_sum_cartanMatrix_mul`: the expansion `Φ j = ∑ i, C i j • φ i`
  of a projective character in the irreducible Brauer characters.
* `TauCeti.projectiveCharacter_of_not_coprime`: a projective character vanishes at the
  `p`-singular elements.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, §9.5, pp. 157–160, §10.1,
  Proposition 10.1.3(5) and Example 10.1.4, and §10.2, pp. 174–178.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Lecture 1, Proposition 1.12, p. 5.
-/

public section

open MonoidAlgebra Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]
variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k G V} {σ : Representation k G W}

end Representation

namespace Subrepresentation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} (σ : Subrepresentation ρ)
  [IsNoetherian (MonoidAlgebra k G) ρ.asModule]
  [IsArtinian (MonoidAlgebra k G) ρ.asModule]
  {S : Type*} [AddCommGroup S] [Module (MonoidAlgebra k G) S]

/-- The Jordan–Hölder multiplicity of `ρ.asModule` is the sum of the multiplicities of the
module carried by a subrepresentation and of the module carried by the quotient
representation. -/
theorem jordanHolderMultiplicity_eq_add_toRepresentation_quotient :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule S =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.toRepresentation.asModule S +
        TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.quotient.asModule S :=
  TauCeti.jordanHolderMultiplicity_eq_add_of_exact
    (Representation.IntertwiningMap.equivLinearMapAsModule σ.toRepresentation ρ σ.subtype)
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ.quotient σ.mkQ)
    σ.subtype_injective σ.mkQ_surjective σ.exact_subtype_mkQ (S := S)

end Subrepresentation

namespace Representation

universe u_1 u_2

section Expansion

variable {k L : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] {G : Type*} [Group G]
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
    [hsubM : Subsingleton ρ.asModule] (g : G) :
    ρ.brauerCharacter p τ g =
      ∑ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule
        (σ i).asModule : L) * (σ i).brauerCharacter p τ g := by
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
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    apply hsub
    have h2 : (⊥ : Submodule k V) = ⊤ := by
      have h3 := congrArg Subrepresentation.toSubmodule h
      rwa [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top] at h3
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ (⊥ : Submodule k V) := by rw [h2]; exact Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule k V) := by rw [h2]; exact Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  obtain ⟨U, hUbot, hUtop⟩ := (not_covBy_iff (lt_of_le_of_ne bot_le hne)).mp hnotcov
  have hchar : ρ.brauerCharacter p τ g = U.toRepresentation.brauerCharacter p τ g +
      U.quotient.brauerCharacter p τ g :=
    _root_.Representation.brauerCharacter_eq_subrepresentation_add_quotient p τ ρ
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
    Subrepresentation.jordanHolderMultiplicity_eq_add_toRepresentation_quotient (σ := U)
  rw [hchar, ih1, ih2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hadd i]; push_cast; ring

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- Auxiliary form of `brauerCharacter_eq_sum_jordanHolderMultiplicity`: the Brauer character
of any representation whose underlying space has finite rank at most `n`, expanded in the
irreducible Brauer characters by Jordan–Hölder multiplicities, under the same pairwise
inequivalence (`hpair`) and completeness (`hcomp`) hypotheses on the family `σ`. -/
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
    exact brauerCharacter_eq_sum_of_subsingleton p τ (hsubV := hsub) (hsubM := hsub) g
  | succ n ih =>
    by_cases hsub : Subsingleton V
    · exact brauerCharacter_eq_sum_of_subsingleton p τ (hsubV := hsub) (hsubM := hsub) g
    by_cases hsimple : IsSimpleModule (MonoidAlgebra k G) ρ.asModule
    · exact brauerCharacter_eq_sum_of_isSimpleModule p τ hpair hcomp (hsimple := hsimple) g
    · exact brauerCharacter_eq_sum_of_not_subsingleton_of_not_isSimpleModule p τ n g ih hfin
        hsub hsimple

omit [Finite G] [∀ (i : I), (σ i).IsIrreducible] in
/-- **Expansion of a Brauer character in the irreducible Brauer characters**
(Webb, Proposition 10.1.3(5)). For every finite-dimensional representation `ρ`, the Brauer
character of `ρ` is the sum over the family `σ` of the Jordan–Hölder multiplicity of
`(σ i).asModule` in `ρ.asModule`, times the Brauer character of `σ i`. The family is part of
the hypotheses: its members are irreducible, pairwise inequivalent (`hpair`), and complete
(`hcomp`: every irreducible representation in the universe of `ρ` is equivalent to some
`σ i`). The sum runs over the whole family; a member that does not occur in `ρ.asModule` has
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

namespace TauCeti

open CategoryTheory

universe u

section ProjectiveCharacter

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type u} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Group G] [Fintype G] {I : Type u} [Fintype I]
  (P : I → (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  (S : I → FGModuleCat.{u} (MonoidAlgebra k G))
  [∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)]
  [IsArtinianRing (MonoidAlgebra k G)]
  [∀ i, Module k ↥(P i).obj] [∀ i, Module k ↥(S i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(P i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(S i).obj]
  [∀ i, FiniteDimensional k ↥(P i).obj] [∀ i, FiniteDimensional k ↥(S i).obj]

/-- **The projective character `Φ`.** The projective character of the finite projective
`k[G]`-module `P i` is its Brauer character: the function `G → L` recording the eigenvalue
data of the group elements, through the fixed identification `τ` of the prime-to-`p` roots of
unity. For the projective cover of a simple module this is the function `Φ_φ` of Webb's §9.5
and §10.2: under the admissibility condition that the order of every `p`-regular element
divides `m`, it is the restriction to the `p`-regular elements of the ordinary character of
any lift of `P i` to a `p`-modular system whose comparison of roots of unity is the one fixed
by `τ`; for inadmissible `m` the eigenvalues outside the `m`-th roots of unity are truncated
by the lift along `τ`. -/
noncomputable def projectiveCharacter (i : I) : G → L :=
  (_root_.Representation.ofModule' (k := k) (G := G) ↥(P i).obj).brauerCharacter p τ

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] [Fintype I]
  [IsArtinianRing (MonoidAlgebra k G)] in
/-- The projective character is the Brauer character of the projective module. -/
theorem projectiveCharacter_def (i : I) :
    projectiveCharacter (p := p) τ P i =
      (_root_.Representation.ofModule' (k := k) (G := G) ↥(P i).obj).brauerCharacter p τ := by
  simp [projectiveCharacter]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] [Fintype I]
  [IsArtinianRing (MonoidAlgebra k G)] in
/-- A projective character vanishes at the `p`-singular elements. -/
theorem projectiveCharacter_of_not_coprime (i : I) {g : G} (hg : ¬ p.Coprime (orderOf g)) :
    projectiveCharacter (p := p) τ P i g = 0 := by
  rw [projectiveCharacter_def]
  exact _root_.Representation.brauerCharacter_of_not_coprime p τ _ hg

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- **Expansion of a projective character in the irreducible Brauer characters**
(Webb, Example 10.1.4). The projective character of the projective cover `P j` is the sum over
the simple modules `S i` of the Cartan matrix entry `C i j`, times the irreducible Brauer
character of `S i`. This is the `p`-regular shadow of the identity `Φ j = ∑ χ, d χ j • χ` over
a `p`-modular system (under the admissibility condition that the order of every `p`-regular
element divides `m`): expanding each ordinary character `χ` on the `p`-regular elements in
the irreducible Brauer characters turns the decomposition numbers `d χ j` into the Cartan
entries `∑ χ, d χ i • d χ j = (Dᵀ D) i j`. The reading of the entries as the product `Dᵀ D`
is for the families as indexed here when `P j` is the projective cover of `S j` for each `j`;
the theorem itself is stated for the two independently given families `P` and `S`, and for
independently ordered families the `Dᵀ D` reading holds after the corresponding reindexing
of the columns. -/
theorem projectiveCharacter_eq_sum_cartanMatrix_mul [Finite G]
    (hind : ∀ i, IsIndecomposableModule (MonoidAlgebra k G) (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[MonoidAlgebra k G] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra k G] (S j : Type u)))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (j : I) (g : G) :
    projectiveCharacter (p := p) τ P j g =
      ∑ i, (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : L) *
        (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).brauerCharacter p τ g := by
  have hpair : Pairwise fun i j ↦ IsEmpty ((_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).Equiv (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S j).obj)) := by
    intro i j hij
    exact ⟨fun φ ↦ (hSnoniso hij).elim
      ((TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj).symm.trans
        ((TauCeti.Representation.asModuleLinearEquivOfEquiv φ).trans
          (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S j).obj)))⟩
  have hcomp : ∀ (W' : Type u) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : _root_.Representation k G W'), τ'.IsIrreducible →
        ∃ i, Nonempty (τ'.Equiv (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj)) := by
    intro W' _ _ _ τ' hτ'
    have hsimple : IsSimpleModule (MonoidAlgebra k G) τ'.asModule :=
      (_root_.Representation.irreducible_iff_isSimpleModule_asModule τ').mp hτ'
    obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      (@FGModuleCat.of (MonoidAlgebra k G) _ τ'.asModule _ _
        (Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) τ'.asModule)) hsimple
    exact ⟨i, ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
      (e.trans (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj).symm)⟩⟩
  have hterm : ∀ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G)
      (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(P j).obj).asModule (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).asModule : ℤ) =
      TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
    intro i
    rw [TauCeti.cartanMatrix_apply]
    exact_mod_cast (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv ↥(P j).obj) _).trans
      (TauCeti.jordanHolderMultiplicity_congr (R := MonoidAlgebra k G) (M := ↥(P j).obj)
        (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj))
  have key := _root_.Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity
    p τ hpair hcomp g
    (ρ := _root_.Representation.ofModule' (k := k) (G := G) ↥(P j).obj)
    (σ := fun i ↦ _root_.Representation.ofModule' (k := k) (G := G) ↥(S i).obj)
  rw [projectiveCharacter_def, key]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← hterm i]
  push_cast
  rfl

end ProjectiveCharacter

end TauCeti
