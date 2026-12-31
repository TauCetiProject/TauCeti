/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.GroupTheory.OrderOfElement.PPart.Section
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.BrauerCharacter.LinearIndependent
import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses.Irreducible
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity

/-!
# The irreducible Brauer characters form a basis

Let `k` be a field of characteristic `p` containing a primitive `m`-th root of unity, and `G` a
finite group in which the order of every `p`-regular element divides `m`. The Brauer characters of
a family of pairwise inequivalent irreducible representations of `G` over `k` which contains every
irreducible representation up to equivalence, read on the `p`-regular classes, form a basis of the
functions on those classes with values in a field `L` of characteristic zero (Webb,
Theorem 10.2.2): they are linearly independent by `TauCeti.linearIndependent_brauerCharacter`, and
the count of such a family over the splitting field `k`,
`TauCeti.card_eq_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur` (Webb, Theorem 9.3.6),
makes the independent family span.

## Main definitions

* `TauCeti.ClassFunction.restrictPRegular`: the restriction of a class function to the `p`-regular
  conjugacy classes.
* `Representation.brauerCharacterPRegular`: the Brauer character as a function on the `p`-regular
  conjugacy classes.
* `TauCeti.brauerCharacterBasis`: the basis of `pRegularConjClasses p G → L` formed by the
  Brauer characters of a complete family of pairwise inequivalent irreducible representations.

## Main results

* `TauCeti.linearIndependent_brauerCharacterPRegular` and
  `TauCeti.span_brauerCharacterPRegular_eq_top`: **the basis theorem**.
* `TauCeti.brauerCharacterBasis_repr_restrictPRegular_eq_iff`: the coordinates of a class function
  are characterized by its expansion at the `p`-regular elements.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Theorem 9.3.6, p. 147, and Theorem 10.2.2,
  p. 176.
-/

public section

open MonoidAlgebra Module

namespace TauCeti

/-- **Restriction to the `p`-regular classes**: a class function on `G`, read on the conjugacy
classes of the elements of order prime to `p`. -/
noncomputable def ClassFunction.restrictPRegular {L G : Type*} [CommSemiring L] [Group G] (p : ℕ) :
    ClassFunction L G →ₗ[L] (pRegularConjClasses p G → L) :=
  LinearMap.funLeft L L Subtype.val ∘ₗ (ClassFunction.equivConjClasses).toLinearMap

/-- The restriction of `f` to the `p`-regular classes takes at the class of `g` the value `f g`. -/
@[simp]
theorem ClassFunction.restrictPRegular_mk {L G : Type*} [CommSemiring L] [Group G] (p : ℕ)
    (f : ClassFunction L G) {g : G} (hg : ConjClasses.mk g ∈ pRegularConjClasses p G) :
    ClassFunction.restrictPRegular p f ⟨ConjClasses.mk g, hg⟩ = f.val g := by
  simp [restrictPRegular, LinearMap.funLeft_apply]

/-- Two class functions have the same restriction to the `p`-regular classes exactly when they
agree at the elements of order prime to `p`. -/
theorem ClassFunction.restrictPRegular_eq_iff {L G : Type*} [CommSemiring L] [Group G] {p : ℕ}
    {f f' : ClassFunction L G} :
    ClassFunction.restrictPRegular p f = ClassFunction.restrictPRegular p f' ↔
      ∀ g : G, p.Coprime (orderOf g) → f.val g = f'.val g := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrFun h ⟨ConjClasses.mk g, (mk_mem_pRegularConjClasses_iff p).2 hg.symm⟩
  · ext ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    simpa using h g ((mk_mem_pRegularConjClasses_iff p).1 hc).symm

end TauCeti

namespace Representation

open TauCeti

variable {k L G V : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The **Brauer character on the `p`-regular classes**: the Brauer character of `ρ` read at a
representative of each `p`-regular conjugacy class of `G`. It does not depend on the
representative (`Representation.brauerCharacterPRegular_mk`). -/
noncomputable def brauerCharacterPRegular (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (ρ : Representation k G V) (c : pRegularConjClasses p G) : L :=
  ClassFunction.toConjClasses ⟨_, ρ.brauerCharacter_mem_classFunction p τ⟩ c

variable (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (ρ : Representation k G V)

/-- The Brauer character on the class of a `p`-regular element `g` is its value at `g`. -/
@[simp]
theorem brauerCharacterPRegular_mk {g : G} (hg : ConjClasses.mk g ∈ pRegularConjClasses p G) :
    ρ.brauerCharacterPRegular p τ ⟨ConjClasses.mk g, hg⟩ = ρ.brauerCharacter p τ g :=
  ClassFunction.toConjClasses_mk _ g

/-- The Brauer character on the `p`-regular classes is the restriction of the class function
`ρ.brauerCharacter p τ`. -/
theorem brauerCharacterPRegular_eq_restrictPRegular :
    ρ.brauerCharacterPRegular p τ = ClassFunction.restrictPRegular p
      ⟨ρ.brauerCharacter p τ, ρ.brauerCharacter_mem_classFunction p τ⟩ := by
  ext ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  simp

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

variable (p : ℕ) [Fact p.Prime] [CharP k p]

variable {L : Type*} [Field L] [CharZero L] {m : ℕ} [NeZero m]
  [HasEnoughRootsOfUnity k m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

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
  refine LinearIndependent.of_comp
    (LinearMap.funLeft L L fun g : {g : G // p.Coprime (orderOf g)} ↦
      ⟨ConjClasses.mk (g : G), (mk_mem_pRegularConjClasses_iff p).mpr g.property.symm⟩) ?_
  convert linearIndependent_brauerCharacter (L := L) p hdvd τ ρ h using 1
  ext i g
  exact (ρ i).brauerCharacterPRegular_mk p τ _

/-- **The irreducible Brauer characters span** (Webb, Theorem 10.2.2): over a field `k` of
characteristic `p` with a primitive `m`-th root of unity, where the order of every `p`-regular
element of the finite group `G` divides `m`, the Brauer characters of a complete family of pairwise
inequivalent irreducible representations of `G` span the functions on the `p`-regular conjugacy
classes. -/
theorem span_brauerCharacterPRegular_eq_top
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Submodule.span L (Set.range fun i ↦ (ρ i).brauerCharacterPRegular p τ) = ⊤ := by
  have hk := scalarSchur_of_hasEnoughRootsOfUnity (k := k) p hdvd
  have hcard := card_eq_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p hk ρ h hcomp
  have : Finite ι :=
    (finite_and_card_le_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p hk ρ h).1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype (pRegularConjClasses p G) := Fintype.ofFinite _
  refine (linearIndependent_brauerCharacterPRegular p τ hdvd ρ h).span_eq_top_of_card_eq_finrank'
    ?_
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, hcard,
    Nat.card_eq_fintype_card]

/-- **The basis of irreducible Brauer characters** (Webb, Theorem 10.2.2): over a field
`k` of characteristic `p` with a primitive `m`-th root of unity, where the order of every
`p`-regular element of the finite group `G` divides `m`, the Brauer characters of a complete family
of pairwise inequivalent irreducible representations of `G`, read on the `p`-regular conjugacy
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

/-- **Coordinates in the basis of irreducible Brauer characters.** The coordinates of the
restriction of a class function `f` to the `p`-regular classes are the unique scalars `a i` with
`f g = ∑ i, a i * φ i g` at every `p`-regular `g`, for `φ i` the Brauer character of `ρ i`. -/
theorem brauerCharacterBasis_repr_restrictPRegular_eq_iff
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i)))
    (f : ClassFunction L G) (a : ι → L) :
    ⇑((brauerCharacterBasis p τ hdvd ρ h hcomp).repr (ClassFunction.restrictPRegular p f)) = a ↔
      ∀ g : G, p.Coprime (orderOf g) → f.val g = ∑ i, a i * (ρ i).brauerCharacter p τ g := by
  let F : ClassFunction L G :=
    ∑ i, a i • ⟨(ρ i).brauerCharacter p τ, (ρ i).brauerCharacter_mem_classFunction p τ⟩
  have hF (g : G) : F.val g = ∑ i, a i * (ρ i).brauerCharacter p τ g := by simp [F]
  have hsum : ClassFunction.restrictPRegular p F =
      (brauerCharacterBasis p τ hdvd ρ h hcomp).equivFun.symm a := by
    simp only [F, map_sum, map_smul, Basis.equivFun_symm_apply, coe_brauerCharacterBasis,
      Representation.brauerCharacterPRegular_eq_restrictPRegular]
  simp only [← hF, ← ClassFunction.restrictPRegular_eq_iff, hsum, LinearEquiv.eq_symm_apply,
    Basis.equivFun_apply]

end TauCeti
