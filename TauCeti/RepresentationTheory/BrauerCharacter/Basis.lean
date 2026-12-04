/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.GroupTheory.OrderOfElement.PPart.Section
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BrauerCharacter.LinearIndependent
import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses.SimpleModule
import TauCeti.RepresentationTheory.OfModule

/-!
# The irreducible Brauer characters form a basis

Let `k` be an algebraically closed field of characteristic `p` and `G` a finite group. A family of
pairwise inequivalent irreducible representations of `G` over `k` which contains every
irreducible representation up to equivalence has as many members as `G` has `p`-regular conjugacy
classes (Webb, Theorem 9.3.6), and its Brauer characters, read on the `p`-regular classes, form a
basis of the functions on those classes with values in a field `L` of characteristic zero (Webb,
Theorem 10.2.2): they are linearly independent by `TauCeti.linearIndependent_brauerCharacter`,
and the count makes the independent family span.

## Main definitions

* `Representation.brauerCharacterPRegular`: the Brauer character as a function on the `p`-regular
  conjugacy classes.
* `TauCeti.brauerCharacterBasis`: the basis of `pRegularConjClasses p G → L` formed by the
  Brauer characters of a complete family of pairwise inequivalent irreducible representations.

## Main results

* `TauCeti.finite_and_natCard_le_card_pRegularConjClasses`: a family of pairwise inequivalent
  irreducible representations is finite, with at most as many members as there are `p`-regular
  classes.
* `TauCeti.natCard_eq_card_pRegularConjClasses`: **the count**; a complete such family has
  exactly as many members as there are `p`-regular classes.
* `TauCeti.linearIndependent_brauerCharacterPRegular` and
  `TauCeti.span_brauerCharacterPRegular_eq_top`: **the basis theorem**.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Theorem 9.3.6, p. 147, and Theorem 10.2.2,
  p. 176.
-/

public section

open MonoidAlgebra Module

namespace Representation

open TauCeti

variable {k L G V : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The **Brauer character on the `p`-regular classes**: the Brauer character of `ρ` read at a
representative of each `p`-regular conjugacy class of `G`. It does not depend on the
representative (`Representation.brauerCharacterPRegular_mk`). -/
noncomputable def brauerCharacterPRegular (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (ρ : Representation k G V) (c : pRegularConjClasses p G) : L :=
  ρ.brauerCharacter p τ (ConjClasses.mk_surjective (c : ConjClasses G)).choose

variable (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (ρ : Representation k G V)

/-- The Brauer character takes the same value at conjugate elements. -/
theorem brauerCharacter_eq_of_isConj {g h : G} (hgh : IsConj g h) :
    ρ.brauerCharacter p τ g = ρ.brauerCharacter p τ h := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hgh
  exact (ρ.brauerCharacter_conj p τ c g).symm

/-- The Brauer character on the class of a `p`-regular element `g` is its value at `g`. -/
@[simp]
theorem brauerCharacterPRegular_mk {g : G} (hg : ConjClasses.mk g ∈ pRegularConjClasses p G) :
    ρ.brauerCharacterPRegular p τ ⟨ConjClasses.mk g, hg⟩ = ρ.brauerCharacter p τ g := by
  have h := (ConjClasses.mk_surjective (ConjClasses.mk g)).choose_spec
  exact ρ.brauerCharacter_eq_of_isConj p τ (ConjClasses.mk_eq_mk_iff_isConj.mp h)

/-- Equivalent representations have the same Brauer character on the `p`-regular classes. -/
theorem Equiv.brauerCharacterPRegular_eq {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {σ : Representation k G W} (φ : ρ.Equiv σ) :
    ρ.brauerCharacterPRegular p τ = σ.brauerCharacterPRegular p τ := by
  ext c
  simp only [brauerCharacterPRegular, φ.brauerCharacter_eq p τ]

end Representation

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]

/-- **At most as many irreducible representations as `p`-regular classes.** Over an
algebraically closed field `k` of characteristic `p`, a family of pairwise inequivalent
irreducible representations of a finite group `G` is finite and has at most as many members as
`G` has `p`-regular conjugacy classes. -/
theorem finite_and_natCard_le_card_pRegularConjClasses {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    Finite ι ∧ Nat.card ι ≤ Nat.card (pRegularConjClasses p G) := by
  refine finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule p k
    (fun i ↦ (ρ i).asModule) fun i j ⟨e⟩ ↦ ?_
  by_contra hij
  exact (h hij).false (Representation.equivOfAsModuleLinearEquiv e)

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
/-- If every irreducible representation on a type in the universe of `k[G]` is equivalent to one
of the `ρ i`, then so is the representation of every simple `k[G]`-module in that universe. -/
private theorem exists_nonempty_linearEquiv_asModule {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i)))
    (M : Type (max u v)) [AddCommGroup M] [Module (MonoidAlgebra k G) M]
    [IsSimpleModule (MonoidAlgebra k G) M] :
    ∃ i, Nonempty (M ≃ₗ[MonoidAlgebra k G] (ρ i).asModule) := by
  let := Module.restrictScalars k (MonoidAlgebra k G) M
  let := IsScalarTower.restrictScalars k (MonoidAlgebra k G) M
  have : FiniteDimensional k M := Module.Finite.trans (MonoidAlgebra k G) M
  obtain ⟨i, ⟨φ⟩⟩ := hcomp M (Representation.ofModule' (k := k) (G := G) M)
    ((Representation.isIrreducible_ofModule'_iff M).mpr inferInstance)
  exact ⟨i, ⟨(Representation.ofModule'AsModuleEquiv M).symm.trans
    (Representation.asModuleLinearEquivOfEquiv φ)⟩⟩

/-- **The count** (Webb, Theorem 9.3.6): over an algebraically closed field `k` of
characteristic `p`, a family of pairwise inequivalent irreducible representations of a finite
group `G` which contains every irreducible representation up to equivalence has exactly as many
members as `G` has `p`-regular conjugacy classes. Completeness is asked of representations on
types in the universe of `k[G]`, where every irreducible representation has a model. -/
theorem natCard_eq_card_pRegularConjClasses {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Nat.card ι = Nat.card (pRegularConjClasses p G) := by
  obtain ⟨_, hle⟩ := finite_and_natCard_le_card_pRegularConjClasses p ρ h
  refine le_antisymm hle ?_
  obtain ⟨S, hS, hSinj, -⟩ := exists_simpleSubmodule_fin_card_pRegularConjClasses.{u, v, 0} p k
    (G := G)
  -- Each simple module `S j` is the module of one of the `ρ i`.
  have key (j : Fin (Nat.card (pRegularConjClasses p G))) :
      ∃ i, Nonempty ((S j) ≃ₗ[MonoidAlgebra k G] (ρ i).asModule) :=
    exists_nonempty_linearEquiv_asModule ρ hcomp (S j)
  choose f hf using key
  have hinj : Function.Injective f := fun j j' hjj' ↦ by
    obtain ⟨φ⟩ := hf j
    obtain ⟨ψ⟩ := hf j'
    rw [hjj'] at φ
    exact hSinj j j' ⟨φ.trans ψ.symm⟩
  simpa using Nat.card_le_card_of_injective f hinj

variable {L : Type*} [Field L] [CharZero L] {m : ℕ} [NeZero m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- **The irreducible Brauer characters are linearly independent on the `p`-regular classes**:
the form of `TauCeti.linearIndependent_brauerCharacter` with the Brauer characters read on the
`p`-regular conjugacy classes. -/
theorem linearIndependent_brauerCharacterPRegular
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent L fun i ↦ (ρ i).brauerCharacterPRegular p τ := by
  -- Reading a function on the `p`-regular classes at the `p`-regular elements.
  let Φ : (pRegularConjClasses p G → L) →ₗ[L] ({g : G // p.Coprime (orderOf g)} → L) :=
    { toFun := fun f g ↦ f ⟨ConjClasses.mk (g : G), (mk_mem_pRegularConjClasses_iff p).mpr
        (Nat.Coprime.symm g.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearIndependent.of_comp Φ ?_
  convert linearIndependent_brauerCharacter (L := L) p hdvd τ ρ h using 1
  ext i g
  exact (ρ i).brauerCharacterPRegular_mk p τ _

/-- **The irreducible Brauer characters span** (Webb, Theorem 10.2.2): over an algebraically
closed field `k` of characteristic `p`, the Brauer characters of a complete family of pairwise
inequivalent irreducible representations of a finite group `G` span the functions on the
`p`-regular conjugacy classes. -/
theorem span_brauerCharacterPRegular_eq_top
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Submodule.span L (Set.range fun i ↦ (ρ i).brauerCharacterPRegular p τ) = ⊤ := by
  have hcard := natCard_eq_card_pRegularConjClasses p ρ h hcomp
  have : Finite ι := (finite_and_natCard_le_card_pRegularConjClasses p ρ h).1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype (pRegularConjClasses p G) := Fintype.ofFinite _
  refine (linearIndependent_brauerCharacterPRegular p τ hdvd ρ h).span_eq_top_of_card_eq_finrank'
    ?_
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, hcard,
    Nat.card_eq_fintype_card]

/-- **The basis of irreducible Brauer characters** (Webb, Theorem 10.2.2): over an algebraically
closed field `k` of characteristic `p`, the Brauer characters of a complete family of pairwise
inequivalent irreducible representations of a finite group `G`, read on the `p`-regular conjugacy
classes, as a basis of the `L`-valued functions on those classes. -/
noncomputable def brauerCharacterBasis
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Basis ι L (pRegularConjClasses p G → L) :=
  .mk (linearIndependent_brauerCharacterPRegular p τ hdvd ρ h)
    (span_brauerCharacterPRegular_eq_top p τ hdvd ρ h hcomp).ge

@[simp]
theorem coe_brauerCharacterBasis
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    ⇑(brauerCharacterBasis p τ hdvd ρ h hcomp) = fun i ↦ (ρ i).brauerCharacterPRegular p τ :=
  Basis.coe_mk _ _

end TauCeti
