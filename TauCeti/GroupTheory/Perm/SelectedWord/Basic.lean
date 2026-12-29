/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.GroupTheory.Perm.ProdCongr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn

/-!
# Words of gates selected by an address

Let `A` be a set of addresses. A table of permutations is a family `(P a)` indexed by `A`, and one
wants to compute it by one sequence of permutations, fixed in advance, in which the address only
chooses which steps are applied and which are skipped. This file sets up the language for that.

A family `h : A → G` in a group is *selected* if some fixed `g : G` is its value at the addresses of
some set, and its other values are `1`. The steps of a computation on a product `S × X`, of a
scratch register `S` and the data `X`, are the *gate families*. They are of two kinds:

* a selected scratch move, whose value at an address is `g × id` for a fixed permutation `g` of `S`,
  or `1`;
* a controlled permutation `(s, x) ↦ (s, q s x)`, the same at every address.

A *word of length `L`* is an ordered product of `L` gate families, that is, an element of the
pointwise power `gateFamilies A Q ^ L` in the monoid `A → Equiv.Perm (S × X)`. So words are
concatenated by `pow_add` and `Set.mul_mem_mul`, and lengthened by `Set.pow_subset_pow_right`. The
set `Q` lists the maps `q : S → Equiv.Perm X` that may be used as controlled permutations.

## Main definitions

* `TauCeti.selectedFamilies`: the families `A → G` that take a fixed value on a set of addresses and
  the value `1` elsewhere.
* `TauCeti.gateFamilies`: the gate families on `S × X`.

## Main results

* `TauCeti.inv_mem_selectedFamilies_pow`, `TauCeti.inv_mem_gateFamilies_pow`: the inverse of a word
  is a word of the same length.
* `TauCeti.comp_mem_selectedFamilies_pow`: a homomorphism takes words to words.
* `TauCeti.addLeft_sum_mem_selectedFamilies_pow`: translations by the sums of `m` vectors over sets
  chosen by the address are a word of length `m`.
* `TauCeti.prodCongrRight_list_prod_mem_gateFamilies_pow`: concatenation of words that act on `X`
  and restore the scratch.
* `TauCeti.mem_gateFamilies_pow_iff`: a word of length `L` is one sequence of `L` permutations of
  `S × X` of which every address applies a subsequence that omits only scratch moves.
-/

public section

open Equiv Set
open scoped Pointwise

namespace TauCeti

variable {A G H S X : Type*} {L : ℕ}

/-! ### Selected families -/

/-- The families `A → G` that are equal to some fixed `g` at the addresses in some set and to `1` at
the others. -/
def selectedFamilies (A G : Type*) [One G] : Set (A → G) :=
  {h | ∃ (s : Set A) (g : G), h = s.mulIndicator fun _ => g}

theorem mem_selectedFamilies_iff [One G] {h : A → G} :
    h ∈ selectedFamilies A G ↔ ∃ (s : Set A) (g : G), h = s.mulIndicator fun _ => g :=
  Iff.rfl

theorem mulIndicator_const_mem_selectedFamilies [One G] (s : Set A) (g : G) :
    (s.mulIndicator fun _ => g) ∈ selectedFamilies A G :=
  ⟨s, g, rfl⟩

@[simp]
theorem one_mem_selectedFamilies [One G] : (1 : A → G) ∈ selectedFamilies A G :=
  ⟨∅, 1, (mulIndicator_empty _).symm⟩

@[simp]
theorem inv_selectedFamilies [Group G] : (selectedFamilies A G)⁻¹ = selectedFamilies A G := by
  have hsub : (selectedFamilies A G)⁻¹ ⊆ selectedFamilies A G := by
    rintro h ⟨s, g, hg⟩
    exact ⟨s, g⁻¹, by rw [← inv_inv h, hg, ← mulIndicator_inv', Pi.inv_def]⟩
  exact hsub.antisymm (Set.inv_subset.1 hsub)

/-- The inverse of a word of length `L` in selected families is such a word. -/
@[simp]
theorem inv_mem_selectedFamilies_pow [Group G] {P : A → G} :
    P⁻¹ ∈ selectedFamilies A G ^ L ↔ P ∈ selectedFamilies A G ^ L := by
  rw [← Set.mem_inv, ← inv_pow, inv_selectedFamilies]

/-- A monoid homomorphism takes a word of length `L` in selected families to such a word. -/
theorem comp_mem_selectedFamilies_pow [Monoid G] [Monoid H] (f : G →* H) {P : A → G}
    (hP : P ∈ selectedFamilies A G ^ L) : f ∘ P ∈ selectedFamilies A H ^ L := by
  have himage : f.compLeft A '' selectedFamilies A G ⊆ selectedFamilies A H := by
    rintro _ ⟨_, ⟨s, g, rfl⟩, rfl⟩
    exact ⟨s, f g, (mulIndicator_comp_of_one f.map_one).symm⟩
  exact pow_subset_pow_left himage (image_pow (f.compLeft A) _ L ▸ mem_image_of_mem _ hP)

/-- Let `v` be a family of `m` vectors. The translations by the sums of `v` over the subsets `β a`
of `Fin m` are a word of `m` selected families. -/
theorem addLeft_sum_mem_selectedFamilies_pow {V : Type*} {m : ℕ} [AddCommGroup V]
    (β : A → Finset (Fin m)) (v : Fin m → V) :
    (fun a => Equiv.addLeft (∑ j ∈ β a, v j)) ∈ selectedFamilies A (Perm V) ^ m := by
  rw [Set.mem_pow]
  refine ⟨fun j => ⟨_, mulIndicator_const_mem_selectedFamilies {a | j ∈ β a}
    (Equiv.addLeft (v j))⟩, funext fun a => ?_⟩
  let ψ : Multiplicative V →* Perm V := AddMonoidHom.toMultiplicativeLeft (AddAction.toPermHom V V)
  have hψ (u : V) : Equiv.addLeft u = ψ (.ofAdd u) := by ext; simp [ψ]
  have hsum : ∑ j ∈ β a, v j = ∑ j, if j ∈ β a then v j else 0 := by simp
  rw [hsum, hψ, ofAdd_sum, ← List.prod_ofFn, map_list_prod, Pi.list_prod_apply, List.map_ofFn,
    List.map_ofFn]
  congr 2
  ext1 j
  by_cases hj : j ∈ β a <;> simp [hj, hψ]

/-! ### Gate families -/

/-- The gate families on `S × X`, indexed by the addresses `A`: the families `a ↦ g × id` or `1`,
the address deciding which, for a permutation `g` of `S`; and the constant families equal to
`(s, x) ↦ (s, q s x)` for some `q ∈ Q`. -/
def gateFamilies (A : Type*) (Q : Set (S → Perm X)) : Set (A → Perm (S × X)) :=
  {h | (∃ (s : Set A) (g : Perm S), h = s.mulIndicator fun _ => g.prodCongr (Equiv.refl X)) ∨
    ∃ q ∈ Q, h = fun _ => prodCongrRight q}

variable {Q Q' : Set (S → Perm X)}

theorem mem_gateFamilies_iff {h : A → Perm (S × X)} :
    h ∈ gateFamilies A Q ↔
      (∃ (s : Set A) (g : Perm S), h = s.mulIndicator fun _ => g.prodCongr (Equiv.refl X)) ∨
        ∃ q ∈ Q, h = fun _ => prodCongrRight q :=
  Iff.rfl

theorem mulIndicator_prodCongr_refl_mem_gateFamilies (s : Set A) (g : Perm S) :
    (s.mulIndicator fun _ => g.prodCongr (Equiv.refl X)) ∈ gateFamilies A Q :=
  .inl ⟨s, g, rfl⟩

theorem const_prodCongrRight_mem_gateFamilies {q : S → Perm X} (hq : q ∈ Q) :
    (fun _ => prodCongrRight q) ∈ gateFamilies A Q :=
  .inr ⟨q, hq, rfl⟩

@[simp]
theorem one_mem_gateFamilies : (1 : A → Perm (S × X)) ∈ gateFamilies A Q := by
  convert mulIndicator_prodCongr_refl_mem_gateFamilies (Q := Q) (∅ : Set A) (1 : Perm S) using 1
  exact (mulIndicator_empty _).symm

@[gcongr]
theorem gateFamilies_mono (hQ : Q ⊆ Q') : gateFamilies A Q ⊆ gateFamilies A Q' :=
  fun _ => Or.imp_right fun ⟨q, hq, h⟩ => ⟨q, hQ hq, h⟩

/-- A word of length `L` in selected families of permutations of `S` acts on `S × X` as a word of
length `L`. -/
theorem prodCongr_refl_mem_gateFamilies_pow {P : A → Perm S}
    (hP : P ∈ selectedFamilies A (Perm S) ^ L) :
    (fun a => (P a).prodCongr (Equiv.refl X)) ∈ gateFamilies A Q ^ L := by
  have hsub : selectedFamilies A (Perm S) ⊆
      ((Perm.prodCongrReflHom S X).compLeft A) ⁻¹' gateFamilies A Q := by
    rintro _ ⟨s, g, rfl⟩
    rw [mem_preimage]
    convert mulIndicator_prodCongr_refl_mem_gateFamilies (Q := Q) s g using 1
    simp only [← Perm.prodCongrReflHom_apply]
    exact (mulIndicator_comp_of_one (map_one (Perm.prodCongrReflHom S X))).symm
  simp only [← Perm.prodCongrReflHom_apply]
  exact pow_subset_pow_left (image_subset_iff.2 hsub)
    (image_pow ((Perm.prodCongrReflHom S X).compLeft A) _ L ▸ mem_image_of_mem _ hP)

@[simp]
theorem inv_gateFamilies : (gateFamilies A Q)⁻¹ = gateFamilies A Q⁻¹ := by
  suffices h : ∀ Q : Set (S → Perm X), (gateFamilies A Q)⁻¹ ⊆ gateFamilies A Q⁻¹ from
    (h Q).antisymm (Set.inv_subset.1 (by simpa using h Q⁻¹))
  rintro Q h (⟨s, g, hg⟩ | ⟨q, hq, hg⟩)
  · convert mulIndicator_prodCongr_refl_mem_gateFamilies (Q := Q⁻¹) s g⁻¹ using 1
    rw [← inv_inv h, hg, ← mulIndicator_inv', Pi.inv_def]
    simp only [← Perm.prodCongrReflHom_apply, map_inv]
  · convert const_prodCongrRight_mem_gateFamilies (A := A) (Q := Q⁻¹) (q := q⁻¹) (by simpa) using 1
    rw [← inv_inv h, hg, ← Perm.prodCongrRightHom_apply, ← Perm.prodCongrRightHom_apply, map_inv,
      Pi.inv_def]

/-- The inverse of a word of length `L` is a word of length `L`, in the inverse controlled
permutations. -/
@[simp]
theorem inv_mem_gateFamilies_pow {P : A → Perm (S × X)} :
    P⁻¹ ∈ gateFamilies A Q ^ L ↔ P ∈ gateFamilies A Q⁻¹ ^ L := by
  rw [← Set.mem_inv, ← inv_pow, inv_gateFamilies]

/-- **Concatenation of words that restore the scratch.** Let `τ j a s` be permutations of `X`, for
`k` values of `j`. If for every `j` the table `a ↦ ((s, x) ↦ (s, τ j a s x))` is a word of length
`L`, then the table of the ordered products over `j` is a word of length `k L`. -/
theorem prodCongrRight_list_prod_mem_gateFamilies_pow {k : ℕ} {τ : Fin k → A → S → Perm X}
    (hτ : ∀ j, (fun a => prodCongrRight (τ j a)) ∈ gateFamilies A Q ^ L) :
    (fun a => prodCongrRight fun s => (List.ofFn fun j => τ j a s).prod) ∈
      gateFamilies A Q ^ (k * L) := by
  rw [mul_comm, pow_mul, Set.mem_pow]
  refine ⟨fun j => ⟨_, hτ j⟩, funext fun a => ?_⟩
  have hprod : (fun s => (List.ofFn fun j => τ j a s).prod) = (List.ofFn fun j => τ j a).prod := by
    ext1 s
    simp [Pi.list_prod_apply, List.map_ofFn, Function.comp_def]
  rw [hprod, ← Perm.prodCongrRightHom_apply, map_list_prod]
  simp [Pi.list_prod_apply, List.map_ofFn, Function.comp_def]

/-- **Words as subsequences of a fixed sequence.** A family `P` is a word of length `L` exactly when
there is one sequence of `L` permutations of `S × X`, each a scratch move `g × id` or a controlled
permutation `(s, x) ↦ (s, q s x)`, such that every `P a` is the ordered product of a subsequence
that omits only scratch moves. The controlled permutations are applied at every address. -/
theorem mem_gateFamilies_pow_iff {P : A → Perm (S × X)} :
    P ∈ gateFamilies A Q ^ L ↔ ∃ h : Fin L → Perm (S × X),
      (∀ j, (∃ g : Perm S, h j = g.prodCongr (Equiv.refl X)) ∨ ∃ q ∈ Q, h j = prodCongrRight q) ∧
      ∀ a, ∃ sel : Fin L → Bool,
        (∀ j, sel j = false → ∃ g : Perm S, h j = g.prodCongr (Equiv.refl X)) ∧
        P a = (List.ofFn fun j => if sel j then h j else 1).prod := by
  classical
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    have hf (j : Fin L) : ∃ (h : Perm (S × X)) (sel : A → Bool),
        ((∃ g : Perm S, h = g.prodCongr (Equiv.refl X)) ∨ ∃ q ∈ Q, h = prodCongrRight q) ∧
        (∀ a, sel a = false → ∃ g : Perm S, h = g.prodCongr (Equiv.refl X)) ∧
        ∀ a, (f j : A → Perm (S × X)) a = if sel a then h else 1 := by
      obtain ⟨s, g, hg⟩ | ⟨q, hq, hg⟩ := (f j).property
      · exact ⟨_, fun a => decide (a ∈ s), .inl ⟨g, rfl⟩, fun _ _ => ⟨g, rfl⟩,
          fun a => by simp [hg, mulIndicator_apply]⟩
      · exact ⟨_, fun _ => true, .inr ⟨q, hq, rfl⟩, by simp, fun a => by simp [hg]⟩
    choose h sel hh hsel hfa using hf
    refine ⟨h, hh, fun a => ⟨fun j => sel j a, fun j => hsel j a, ?_⟩⟩
    simp [Pi.list_prod_apply, List.map_ofFn, Function.comp_def, hfa]
  · rintro ⟨h, hh, hP⟩
    choose sel hsel hP using hP
    have hf (j : Fin L) : (fun a => if sel a j then h j else 1) ∈ gateFamilies A Q := by
      by_cases hg : ∃ g : Perm S, h j = g.prodCongr (Equiv.refl X)
      · obtain ⟨g, hg⟩ := hg
        convert mulIndicator_prodCongr_refl_mem_gateFamilies (Q := Q) {a | sel a j} g using 1
        ext1 a
        simp [mulIndicator_apply, hg]
      · obtain ⟨q, hq, hq'⟩ := (hh j).resolve_left hg
        have hall (a : A) : sel a j = true := by
          by_contra ha
          exact hg (hsel a j (by simpa using ha))
        simpa [hall, hq'] using const_prodCongrRight_mem_gateFamilies (A := A) hq
    refine ⟨fun j => ⟨_, hf j⟩, funext fun a => ?_⟩
    simp [Pi.list_prod_apply, List.map_ofFn, Function.comp_def, hP]

end TauCeti
