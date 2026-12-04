/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Ring.Int.Units

/-!
# Abstract Stickelberger systems and symmetric Euler factors

A Stickelberger system attaches to each finite set `Q` of places an element `Θ_Q` in a monoid
algebra `MonoidAlgebra O (C Q)` whose evaluations at characters of modulus `Q` change by symmetric
Euler factors `∏_{e ∈ exps} (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e))` whenever an auxiliary place
`P` is inserted into `Q`.

This file provides the purely algebraic core of this formalism, independent of class-group and
`ℓ`-adic realizations:

* `TauCeti.evalMonoidAlgebra`: the `O`-linear map `MonoidAlgebra O C →ₗ[O] R` evaluating `f : G → R`
  along a section `lift : C → G`, with `TauCeti.evalMonoidAlgebra_single`,
  `TauCeti.map_evalMonoidAlgebra`, `TauCeti.evalMonoidAlgebra_sum_single`,
  `TauCeti.evalMonoidAlgebra_eq_of_comp_eq`, and `TauCeti.evalMonoidAlgebra_const_one_mem_range`.
* `TauCeti.symmetricEulerFactor`: the symmetric Euler factor
  `∏ e ∈ exps, (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e))` over a division ring or field `K`, with
  `TauCeti.symmetricEulerFactor_nil`, `TauCeti.symmetricEulerFactor_cons`,
  `TauCeti.symmetricEulerFactor_append`, `TauCeti.symmetricEulerFactor_inv`,
  `TauCeti.symmetricEulerFactor_zpow_units`, `TauCeti.symmetricEulerFactor_perm`, and
  `TauCeti.map_symmetricEulerFactor`.
* `TauCeti.StickelbergerSystem`: the abstract norm-compatible family of monoid-algebra elements
  for a base element `g₀` at which the twisting character is nontrivial, with
  `TauCeti.StickelbergerSystem.twistChar_ne_one`, the multi-place norm relation
  `TauCeti.StickelbergerSystem.evalMonoidAlgebra_element_union`,
  its empty-base specialization `TauCeti.StickelbergerSystem.evalMonoidAlgebra_element_of_isAux`,
  and `TauCeti.StickelbergerSystem.evalMonoidAlgebra_one_element_mem_range`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/Selmer/StickelbergerSystems.lean`:
`New.Selmer.groupRingEval`, `New.Selmer.map_groupRingEval`, `New.Selmer.groupRingEval_sum_single`,
`New.Selmer.eulerFactor`, `New.Selmer.eulerFactor_nil`, `New.Selmer.eulerFactor_cons`,
`New.Selmer.eulerFactor_zpow_units`, `New.Selmer.StickelbergerSystem`,
`New.Selmer.StickelbergerSystem.norm_groupRingEval_one_element_le_one`, and
`New.Selmer.StickelbergerSystem.groupRingEval_element_union`.
-/

public section

namespace TauCeti

section EvalMonoidAlgebra

variable {O C G R R' : Type*} [Semiring O] [AddCommMonoid R] [Module O R]
  [AddCommMonoid R'] [Module O R']

/-- The `O`-linear map evaluating `f : G → R` on `MonoidAlgebra O C` along a section
`lift : C → G`, sending `MonoidAlgebra.single c r` to `r • f (lift c)`. -/
noncomputable def evalMonoidAlgebra (lift : C → G) (f : G → R) :
    MonoidAlgebra O C →ₗ[O] R where
  toFun a := Finsupp.linearCombination O (fun c ↦ f (lift c)) a.coeff
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluating `f` at a single basis element `MonoidAlgebra.single c r` gives `r • f (lift c)`. -/
@[simp]
theorem evalMonoidAlgebra_single (lift : C → G) (f : G → R) (c : C) (r : O) :
    evalMonoidAlgebra lift f (MonoidAlgebra.single c r) = r • f (lift c) := by
  simp [evalMonoidAlgebra]

/-- An `O`-linear map commutes with `evalMonoidAlgebra`. -/
theorem map_evalMonoidAlgebra (lift : C → G) (L : R →ₗ[O] R') (f : G → R)
    (a : MonoidAlgebra O C) :
    L (evalMonoidAlgebra lift f a) = evalMonoidAlgebra lift (fun g ↦ L (f g)) a :=
  Finsupp.apply_linearCombination O L _ a.coeff

/-- Evaluating `f` at a finite sum `∑ i ∈ s, MonoidAlgebra.single (u i) (c i)` gives
`∑ i ∈ s, c i • f (lift (u i))`. -/
theorem evalMonoidAlgebra_sum_single {α : Type*} (lift : C → G) (s : Finset α) (f : G → R)
    (u : α → C) (c : α → O) :
    evalMonoidAlgebra lift f (∑ i ∈ s, MonoidAlgebra.single (u i) (c i)) =
      ∑ i ∈ s, c i • f (lift (u i)) := by
  simp [map_sum]

/-- If `f` takes the same values on two sections `lift₁, lift₂ : C → G`, then `evalMonoidAlgebra`
does not depend on the choice of section. -/
theorem evalMonoidAlgebra_eq_of_comp_eq {lift₁ lift₂ : C → G} {f : G → R}
    (h : ∀ c : C, f (lift₁ c) = f (lift₂ c)) (a : MonoidAlgebra O C) :
    evalMonoidAlgebra lift₁ f a = evalMonoidAlgebra lift₂ f a := by
  simp only [evalMonoidAlgebra, LinearMap.coe_mk, AddHom.coe_mk, funext h]

/-- Evaluating the constant `1` function on any element of `MonoidAlgebra O C` lands in the image
of `algebraMap O K`. -/
theorem evalMonoidAlgebra_const_one_mem_range {O' K : Type*} [CommSemiring O'] [Semiring K]
    [Algebra O' K] (lift : C → G) (a : MonoidAlgebra O' C) :
    evalMonoidAlgebra lift (fun _ ↦ (1 : K)) a ∈ Set.range (algebraMap O' K) := by
  refine ⟨evalMonoidAlgebra lift (fun _ ↦ (1 : O')) a, ?_⟩
  simpa using map_evalMonoidAlgebra lift (Algebra.linearMap O' K) (fun _ ↦ (1 : O')) a

end EvalMonoidAlgebra

section SymmetricEulerFactor

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The symmetric Euler factor `∏_{e ∈ exps} (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e))` attached
to a list of integer exponents `exps`, an eigenvalue `a : K`, and a parameter `q : K`. -/
def symmetricEulerFactor (exps : List ℤ) (a q : K) : K :=
  (exps.map fun e ↦ (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e))).prod

/-- The symmetric Euler factor of the empty exponent list is `1`. -/
@[simp]
theorem symmetricEulerFactor_nil (a q : K) : symmetricEulerFactor [] a q = 1 := by
  simp [symmetricEulerFactor]

/-- Cons unfolding of `symmetricEulerFactor`. -/
@[simp]
theorem symmetricEulerFactor_cons (e : ℤ) (exps : List ℤ) (a q : K) :
    symmetricEulerFactor (e :: exps) a q =
      (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e)) * symmetricEulerFactor exps a q := by
  simp [symmetricEulerFactor]

/-- Concatenating exponent lists multiplies symmetric Euler factors. -/
@[simp]
theorem symmetricEulerFactor_append (exps₁ exps₂ : List ℤ) (a q : K) :
    symmetricEulerFactor (exps₁ ++ exps₂) a q =
      symmetricEulerFactor exps₁ a q * symmetricEulerFactor exps₂ a q := by
  simp [symmetricEulerFactor]

/-- Ring homomorphisms between division rings preserve `symmetricEulerFactor`. -/
theorem map_symmetricEulerFactor {L : Type*} [DivisionRing L] (φ : K →+* L) (exps : List ℤ)
    (a q : K) :
    φ (symmetricEulerFactor exps a q) = symmetricEulerFactor exps (φ a) (φ q) := by
  induction exps with
  | nil => simp
  | cons e exps ih =>
    simp [symmetricEulerFactor_cons, ih, map_zpow₀]

end DivisionRing

section Field

variable {K : Type*} [Field K]

/-- Over a field, the symmetric Euler factor is invariant under inverting `a`. -/
@[simp]
theorem symmetricEulerFactor_inv (exps : List ℤ) (a q : K) :
    symmetricEulerFactor exps a⁻¹ q = symmetricEulerFactor exps a q := by
  induction exps with
  | nil => simp
  | cons e exps ih =>
    simp only [symmetricEulerFactor_cons, inv_inv, ih, mul_comm (1 - a⁻¹ * q ^ (-e))]

/-- Over a field, the symmetric Euler factor is invariant under replacing `a` by `a ^ (±1)`. -/
theorem symmetricEulerFactor_zpow_units (exps : List ℤ) (a q : K) (δ : ℤˣ) :
    symmetricEulerFactor exps (a ^ (δ : ℤ)) q = symmetricEulerFactor exps a q := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · simp
  · simp

/-- Over a field, permuting the exponent list leaves `symmetricEulerFactor` unchanged. -/
theorem symmetricEulerFactor_perm {exps₁ exps₂ : List ℤ} (h : exps₁.Perm exps₂) (a q : K) :
    symmetricEulerFactor exps₁ a q = symmetricEulerFactor exps₂ a q :=
  (h.map _).prod_eq

end Field

end SymmetricEulerFactor

section Stickelberger

/-- An abstract Stickelberger system over an index type `ι` of places, a monoid `G`, a coefficient
semiring `O` mapping into a field `K`, a family of targets `C Q` with lifts `lift Q : C Q → G`, an
auxiliary-set predicate `IsAux`, a character-modulus predicate `HasModulus`, place parameters
`q : ι → K`, a Frobenius predicate `IsFrob`, and a base element `g₀ : G` at which the twisting
character is nontrivial. -/
structure StickelbergerSystem (O : Type*) {ι G K : Type*} [DecidableEq ι] [CommSemiring O]
    [Field K] [Algebra O K] [Monoid G] (C : Finset ι → Type*) (lift : ∀ Q : Finset ι, C Q → G)
    (IsAux : Finset ι → Prop) (HasModulus : Finset ι → (G →* K) → Prop)
    (q : ι → K) (IsFrob : ι → G → Prop) (g₀ : G) where
  /-- The twisting character `ϑ : G →* Kˣ`. -/
  twistChar : G →* Kˣ
  /-- The twisting character is nontrivial at the base element `g₀`. -/
  twistChar_apply_ne_one : twistChar g₀ ≠ 1
  /-- The list of integer exponents entering the symmetric Euler factors. -/
  exponents : List ℤ
  /-- The monoid-algebra element `Θ_Q ∈ MonoidAlgebra O (C Q)` attached to each finite set `Q`. -/
  element (Q : Finset ι) : MonoidAlgebra O (C Q)
  /-- The trivial character does not vanish at `Θ_∅`. -/
  one_element_empty_ne_zero :
    evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅) ≠ 0
  /-- Single-place norm relation: inserting an auxiliary place `P ∉ Q` multiplies evaluations at
  characters of modulus `Q` by the symmetric Euler factor at a Frobenius element `φ` for `P`. -/
  evalMonoidAlgebra_element_insert (Q : Finset ι) (P : ι) (hP : P ∉ Q)
    (hQ : IsAux (insert P Q)) (ψ : G →* K) (hψ : HasModulus Q ψ) (φ : G) (hφ : IsFrob P φ) :
    evalMonoidAlgebra (lift (insert P Q)) ψ (element (insert P Q)) =
      evalMonoidAlgebra (lift Q) ψ (element Q) *
        symmetricEulerFactor exponents ((twistChar φ : K) * ψ φ) (q P)

namespace StickelbergerSystem

variable {O ι G K : Type*} [DecidableEq ι] [CommSemiring O] [Field K] [Algebra O K] [Monoid G]
  {C : Finset ι → Type*} {lift : ∀ Q : Finset ι, C Q → G}
  {IsAux : Finset ι → Prop} {HasModulus : Finset ι → (G →* K) → Prop}
  {q : ι → K} {IsFrob : ι → G → Prop} {g₀ : G}

/-- The twisting character of a Stickelberger system is nontrivial. -/
theorem twistChar_ne_one (Y : StickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀) :
    Y.twistChar ≠ 1 := fun h ↦ Y.twistChar_apply_ne_one (by simp [h])

/-- The trivial-character evaluation of `Y.element Q` lies in the image of `algebraMap O K`. -/
theorem evalMonoidAlgebra_one_element_mem_range
    (Y : StickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀) (Q : Finset ι) :
    evalMonoidAlgebra (lift Q) (1 : G →* K) (Y.element Q) ∈ Set.range (algebraMap O K) :=
  evalMonoidAlgebra_const_one_mem_range (lift Q) (Y.element Q)

/-- **Multi-place norm relation.** When `IsAux` is downward-closed and `HasModulus · ψ` is
upward-closed, inserting a finite set `I` disjoint from `Q` with `IsAux (Q ∪ I)` multiplies the
evaluation at `ψ` by the product of the symmetric Euler factors over `I`. -/
theorem evalMonoidAlgebra_element_union
    (Y : StickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀)
    {Q I : Finset ι} {ψ : G →* K}
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (hdisj : Disjoint Q I) (haux : IsAux (Q ∪ I)) (hψ : HasModulus Q ψ)
    {φ : ι → G} (hφ : ∀ v ∈ I, IsFrob v (φ v)) :
    evalMonoidAlgebra (lift (Q ∪ I)) ψ (Y.element (Q ∪ I)) =
      evalMonoidAlgebra (lift Q) ψ (Y.element Q) *
        ∏ v ∈ I, symmetricEulerFactor Y.exponents ((Y.twistChar (φ v) : K) * ψ (φ v)) (q v) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.prod_empty, mul_one]
  | insert v I hv ih =>
    obtain ⟨hvQ, hdisj'⟩ := Finset.disjoint_insert_right.1 hdisj
    obtain ⟨hφv, hφ'⟩ := (Finset.forall_mem_insert ..).1 hφ
    rw [Finset.union_insert] at haux ⊢
    have hinsert := Y.evalMonoidAlgebra_element_insert (Q ∪ I) v (Finset.notMem_union.2 ⟨hvQ, hv⟩)
      haux ψ (hMod_mono Finset.subset_union_left hψ) (φ v) hφv
    rw [hinsert, Finset.prod_insert hv,
      ih hdisj' (hAux_anti (Finset.subset_insert _ _) haux) hφ', mul_assoc, mul_comm (∏ _ ∈ _, _)]

/-- Empty-base specialization of `evalMonoidAlgebra_element_union`: for an auxiliary set `I` and
a character `ψ` of modulus `∅`, evaluating `Y.element I` at `ψ` multiplies the `∅`-evaluation by
the product of the symmetric Euler factors over `I`. -/
theorem evalMonoidAlgebra_element_of_isAux
    (Y : StickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀)
    {I : Finset ι} {ψ : G →* K}
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (haux : IsAux I) (hψ : HasModulus ∅ ψ)
    {φ : ι → G} (hφ : ∀ v ∈ I, IsFrob v (φ v)) :
    evalMonoidAlgebra (lift I) ψ (Y.element I) =
      evalMonoidAlgebra (lift ∅) ψ (Y.element ∅) *
        ∏ v ∈ I, symmetricEulerFactor Y.exponents ((Y.twistChar (φ v) : K) * ψ (φ v)) (q v) := by
  have h := Y.evalMonoidAlgebra_element_union hAux_anti hMod_mono (Finset.disjoint_empty_left I)
    (by simpa using haux) hψ hφ
  rwa [Finset.empty_union] at h

end StickelbergerSystem

end Stickelberger

end TauCeti
