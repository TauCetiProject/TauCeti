/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.System.LatticeFlip
import Mathlib.Data.Finsupp.WellFounded
import TauCeti.Data.Finsupp.Single
import TauCeti.RingTheory.LocalRing.Module

/-!
# The classes of a two-sided boson system are linearly independent

Let `S` be a `TauCeti.BosonSystem` with `u ≠ 0`, and let `A` be a local ring with maximal ideal `𝔪`
such that every parameter of `S` is the image of an element of `𝔪`. The classes of the words in the
lowering operators `Fᵢ` span the lattice `L_β` modulo `𝔪`. This file proves that distinct classes
are linearly independent, so that they form a basis of `L_β / 𝔪 L_β`, and that `Eᵢ` and `Fᵢ` are
partial inverses of each other on them: `Fᵢ` is injective on the classes, `Eᵢ` inverts it on its
image, and `Eᵢ` sends the other classes to zero. All statements are about representatives in `L_β`.

The sum of all `L_β` is `TauCeti.wordLattice`. Since the homogeneous parts of a `BosonSystem` are
independent, classes of different degrees are different modulo `𝔪` times this sum, and a class
contains exactly one of the chosen words `TauCeti.BosonSystem.classRep`.

## Main results

* `TauCeti.BosonSystem.coeff_mem_of_sum_mem`: distinct classes are linearly independent modulo `𝔪`.
* `TauCeti.BosonSystem.coeff_mem_of_E_sum_mem`: the classes that `Eⱼ` does not kill have
  coefficients in `𝔪` in every combination that it kills.
* `TauCeti.BosonSystem.notMem_smul_lattice_of_mem_classes`: no class is zero modulo `𝔪`.
* `TauCeti.BosonSystem.E_sub_mem_iff_F_sub_mem`: `Eᵢ y ≡ x` if and only if `Fᵢ x ≡ y`.
* `TauCeti.BosonSystem.eq_zero_of_forall_E_mem`: only the class of `u` is killed by all `Eᵢ`.
* `TauCeti.BosonSystem.IsWord.eq_u_iff`: `u` is the only word that every `Eᵢ` maps to zero modulo
  `𝔪`.
* `TauCeti.BosonSystem.existsUnique_sub_classRep_mem`: every member of a class is congruent to
  exactly one chosen word.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §4.
-/

public section

namespace TauCeti

namespace BosonSystem

open Finset Finsupp _root_.IsLocalRing TwoSidedBoson

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] {S : BosonSystem I K V}
  {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]

omit [Algebra A K] [IsScalarTower A K V] in
private theorem coeff_mem_of_sum_mem_zero (hu : S.u ≠ 0) {ι : Type*} (t : Finset ι) (b : ι → V)
    (a : ι → A) (hb : ∀ i ∈ t, b i ∈ S.classes A 0)
    (hne : ∀ i ∈ t, ∀ j ∈ t, b i - b j ∈ maximalIdeal A • S.lattice A 0 → i = j)
    (hsum : ∑ i ∈ t, a i • b i ∈ maximalIdeal A • S.lattice A 0) {i : ι} (hi : i ∈ t) :
    a i ∈ maximalIdeal A := by
  have hbu (j : ι) (hj : j ∈ t) : b j - S.u ∈ maximalIdeal A • S.lattice A 0 := by
    obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 (hb j hj)
    rwa [isOperatorWord_zero.1 hw] at h
  have ht : t = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => hne j hj i hi ?_⟩
    simpa using sub_mem (hbu j hj) (hbu i hi)
  subst ht
  rw [sum_singleton] at hsum
  have h1 := sub_mem hsum (Submodule.smul_mem _ (a i) (hbu i hi))
  rw [← smul_sub, sub_sub_cancel, lattice, contentWordLattice_zero] at h1
  obtain ⟨e, he, h1⟩ := Submodule.mem_smul_span_singleton.1 h1
  exact (Submodule.sub_mem_iff_left _ he).1
    (TauCeti.IsLocalRing.mem_maximalIdeal_of_smul_eq_zero hu (by rw [sub_smul, h1, sub_self]))

variable (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

/-- The induction step for the independence of the classes: apply `Eⱼ`, and use the independence in
degree `γ` for the classes that `Eⱼ` does not kill. -/
private theorem coeff_mem_of_sum_mem_step {ι : Type*} {γ : I →₀ ℕ} {j : I}
    (ih : ∀ (t : Finset ι) (b : ι → V) (a : ι → A), (∀ i ∈ t, b i ∈ S.classes A γ) →
      (∀ i ∈ t, ∀ j ∈ t, b i - b j ∈ maximalIdeal A • S.lattice A γ → i = j) →
      ∑ i ∈ t, a i • b i ∈ maximalIdeal A • S.lattice A γ → ∀ i ∈ t, a i ∈ maximalIdeal A)
    (t : Finset ι) (b : ι → V) (a : ι → A) (hb : ∀ i ∈ t, b i ∈ S.classes A (γ + single j 1))
    (hne : ∀ i ∈ t, ∀ k ∈ t, b i - b k ∈ maximalIdeal A • S.lattice A (γ + single j 1) → i = k)
    (hsum : S.E j (∑ i ∈ t, a i • b i) ∈ maximalIdeal A • S.lattice A γ) {i : ι} (hi : i ∈ t)
    (hEi : S.E j (b i) ∉ maximalIdeal A • S.lattice A γ) : a i ∈ maximalIdeal A := by
  classical
  have key (k : ι) (hk : k ∈ t ∧ S.E j (b k) ∉ maximalIdeal A • S.lattice A γ) :=
    (E_mem_smul_lattice_or hpA j (hb k hk.1)).resolve_left hk.2
  refine ih {k ∈ t | S.E j (b k) ∉ maximalIdeal A • S.lattice A γ} (fun k => S.E j (b k)) a
    (fun k hk => (key k (mem_filter.1 hk)).1) (fun k hk l hl h => ?_) ?_ i
    (mem_filter.2 ⟨hi, hEi⟩)
  · have hk := mem_filter.1 hk
    have hl := mem_filter.1 hl
    have h3 := apply_mem_smul_contentWordLattice j h
    rw [map_sub] at h3
    refine hne k hk.1 l hl.1 ?_
    convert add_mem (sub_mem h3 (key k hk).2) (key l hl).2 using 1
    abel
  · simp only [map_sum, LinearMap.map_smul_of_tower] at hsum
    rw [← sum_filter_not_add_sum_filter t
      fun k => S.E j (b k) ∉ maximalIdeal A • S.lattice A γ] at hsum
    exact (Submodule.add_mem_iff_right _ (sum_mem fun k hk =>
      Submodule.smul_mem _ _ (not_not.1 (mem_filter.1 hk).2))).1 hsum

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
and let `u ≠ 0`. Then **distinct classes are linearly independent**: if members `bᵢ` of
`S.classes A β` are pairwise incongruent modulo `𝔪` and `∑ aᵢ bᵢ` is zero modulo `𝔪`, then every
`aᵢ` is in `𝔪`. -/
theorem coeff_mem_of_sum_mem (hu : S.u ≠ 0) {ι : Type*} {β : I →₀ ℕ} (t : Finset ι) (b : ι → V)
    (a : ι → A) (hb : ∀ i ∈ t, b i ∈ S.classes A β)
    (hne : ∀ i ∈ t, ∀ j ∈ t, b i - b j ∈ maximalIdeal A • S.lattice A β → i = j)
    (hsum : ∑ i ∈ t, a i • b i ∈ maximalIdeal A • S.lattice A β) {i : ι} (hi : i ∈ t) :
    a i ∈ maximalIdeal A := by
  induction β using WellFoundedLT.induction generalizing t b a i with
  | _ β ih =>
    rcases eq_or_ne β 0 with rfl | hβ
    · exact coeff_mem_of_sum_mem_zero hu t b a hb hne hsum hi
    obtain ⟨j, γ, y, rfl, hy, hcong⟩ := exists_sub_apply_mem_of_mem_contentWordClasses hβ (hb i hi)
    have hγ : γ < γ + single j 1 := lt_add_single γ j one_pos
    refine coeff_mem_of_sum_mem_step hpA
      (fun t b a hb hne hsum i hi => ih γ hγ t b a hb hne hsum hi) t b a hb hne
      (E_mem_smul_lattice hpA j hsum) hi fun h => ?_
    have h1 := E_sub_mem_of_sub_F_mem hpA j hcong
    have h2 := ih γ hγ {i} (fun _ => y) (fun _ => 1) (fun _ _ => hy.mem_contentWordClasses)
      (fun k hk l hl _ => (mem_singleton.1 hk).trans (mem_singleton.1 hl).symm)
      (by simpa using sub_mem h h1) (mem_singleton_self i)
    exact (maximalIdeal A).one_notMem h2

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`.
If `Eⱼ` maps `∑ aᵢ bᵢ` to zero modulo `𝔪`, for pairwise incongruent members `bᵢ` of the classes,
then `aᵢ ∈ 𝔪` for every `bᵢ` that `Eⱼ` does not map to zero modulo `𝔪`. -/
theorem coeff_mem_of_E_sum_mem {ι : Type*} {γ : I →₀ ℕ} {j : I} (t : Finset ι) (b : ι → V)
    (a : ι → A) (hb : ∀ i ∈ t, b i ∈ S.classes A (γ + single j 1))
    (hne : ∀ i ∈ t, ∀ k ∈ t, b i - b k ∈ maximalIdeal A • S.lattice A (γ + single j 1) → i = k)
    (hsum : S.E j (∑ i ∈ t, a i • b i) ∈ maximalIdeal A • S.lattice A γ) {i : ι} (hi : i ∈ t)
    (hEi : S.E j (b i) ∉ maximalIdeal A • S.lattice A γ) : a i ∈ maximalIdeal A := by
  have hu : S.u ≠ 0 := fun hu => hEi <| by
    have h := mem_contentWordLattice_of_mem_contentWordClasses (hb i hi)
    simp only [hu, contentWordLattice_zero_vector, Submodule.mem_bot] at h
    simp [h]
  exact coeff_mem_of_sum_mem_step hpA
    (fun t b a hb hne hsum _ hi => coeff_mem_of_sum_mem hpA hu t b a hb hne hsum hi)
    t b a hb hne hsum hi hEi

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
and let `u ≠ 0`. Then no class is zero modulo `𝔪`. -/
theorem notMem_smul_lattice_of_mem_classes (hu : S.u ≠ 0) {β : I →₀ ℕ} {x : V}
    (hx : x ∈ S.classes A β) : x ∉ maximalIdeal A • S.lattice A β := fun h =>
  (maximalIdeal A).one_notMem <|
    coeff_mem_of_sum_mem hpA hu {()} (fun _ => x) (fun _ => 1) (fun _ _ => hx)
      (fun _ _ _ _ _ => rfl) (by simpa using h) (mem_singleton_self ())

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`.
Then **the operators `Eᵢ` and `Fᵢ` are partial inverses of each other on the classes**: for classes
`x` and `y`, modulo `𝔪`, `Eᵢ y ≡ x` if and only if `Fᵢ x ≡ y`. The operator `Eᵢ` can send
a class to zero modulo `𝔪`, so it is not an inverse of `Fᵢ` on all classes. -/
theorem E_sub_mem_iff_F_sub_mem {β : I →₀ ℕ} {i : I} {x y : V}
    (hx : x ∈ S.classes A β) (hy : y ∈ S.classes A (β + single i 1)) :
    S.E i y - x ∈ maximalIdeal A • S.lattice A β ↔
      S.F i x - y ∈ maximalIdeal A • S.lattice A (β + single i 1) := by
  rcases eq_or_ne S.u 0 with hu | hu
  · have hx := mem_contentWordLattice_of_mem_contentWordClasses hx
    have hy := mem_contentWordLattice_of_mem_contentWordClasses hy
    simp only [hu, contentWordLattice_zero_vector, Submodule.mem_bot] at hx hy
    simp [hx, hy]
  constructor
  · intro h
    rcases E_mem_smul_lattice_or hpA i hy with h1 | ⟨-, h1⟩
    · exact absurd (by simpa using sub_mem h1 h) (notMem_smul_lattice_of_mem_classes hpA hu hx)
    · have h2 := apply_mem_smul_contentWordLattice i h
      rw [map_sub] at h2
      simpa using sub_mem h1 h2
  · exact fun h => E_sub_mem_of_sub_F_mem hpA i (by simpa using neg_mem h)

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
and let `u ≠ 0`. Then **the class of `u` is the only class killed by every `Eᵢ`**: a class with
`Eᵢ x ≡ 0` modulo `𝔪` for every `i` occurring in its degree has degree zero. -/
theorem eq_zero_of_forall_E_mem (hu : S.u ≠ 0) {β : I →₀ ℕ} {x : V} (hx : x ∈ S.classes A β)
    (h : ∀ i γ, β = γ + single i 1 → S.E i x ∈ maximalIdeal A • S.lattice A γ) : β = 0 := by
  by_contra hβ
  obtain ⟨i, γ, y, rfl, hy, h1⟩ := exists_sub_apply_mem_of_mem_contentWordClasses hβ hx
  have h2 := E_sub_mem_of_sub_F_mem hpA i h1
  exact notMem_smul_lattice_of_mem_classes hpA hu hy.mem_contentWordClasses
    (by simpa using sub_mem (h i γ rfl) h2)

/-! ### Classes of different degrees -/

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `u ≠ 0`. Then no class is zero modulo `𝔪` times the lattice
of all words. -/
theorem notMem_smul_wordLattice_of_mem_classes (hu : S.u ≠ 0) {β : I →₀ ℕ} {x : V}
    (hx : x ∈ S.classes A β) : x ∉ maximalIdeal A • wordLattice A S.F S.u := fun h =>
  notMem_smul_lattice_of_mem_classes hpA hu hx
    ((mem_smul_wordLattice_iff (mem_piece_of_mem_classes hx)).1 h)

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `u ≠ 0`. If a member of a class of degree `β` is congruent to
a vector of degree `γ`, modulo `𝔪` times the lattice of all words, then `β = γ`. -/
theorem degree_eq_of_sub_mem_smul_wordLattice (hu : S.u ≠ 0) {β γ : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.classes A β) (hy : y ∈ S.piece γ)
    (h : x - y ∈ maximalIdeal A • wordLattice A S.F S.u) : β = γ := by
  by_contra hne
  exact notMem_smul_lattice_of_mem_classes hpA hu hx <|
    mem_smul_lattice_of_sub_mem (mem_piece_of_mem_classes hx)
      (Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem (Ne.symm hne) hy)) h

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`, and let `u ≠ 0`. Then two chosen words, of any degrees, that are
congruent modulo `𝔪` times the lattice of all words have the same index. -/
theorem eq_of_classRep_sub_mem_smul_wordLattice (hu : S.u ≠ 0) {m n : Σ β, S.ClassIndex A β}
    (h : S.classRep A m - S.classRep A n ∈ maximalIdeal A • wordLattice A S.F S.u) : m = n := by
  have hw (n : Σ β, S.ClassIndex A β) : S.classRep A n ∈ S.piece n.1 :=
    IsWord.mem_piece (isOperatorWord_contentWordClassRep n)
  obtain ⟨β, b⟩ := m
  obtain ⟨γ, c⟩ := n
  obtain rfl : β = γ := degree_eq_of_sub_mem_smul_wordLattice hpA hu
    (contentWordClassRep_mem_contentWordClasses ⟨β, b⟩) (hw ⟨γ, c⟩) h
  rw [eq_of_contentWordClassRep_sub_mem
    ((mem_smul_wordLattice_iff (sub_mem (hw ⟨β, b⟩) (hw ⟨β, c⟩))).1 h)]

/-- **Every class contains exactly one chosen word.** Let every parameter be the image of an element
of the maximal ideal `𝔪` of the local ring `A`, which acts on `V` through `K`, and let `u ≠ 0`. Then
a vector congruent to a word modulo `𝔪` is congruent to exactly one chosen word. -/
theorem existsUnique_sub_classRep_mem (hu : S.u ≠ 0) {β : I →₀ ℕ} {x : V}
    (hx : x ∈ S.classes A β) :
    ∃! n, x - S.classRep A n ∈ maximalIdeal A • wordLattice A S.F S.u := by
  obtain ⟨b, hb⟩ := exists_sub_contentWordClassRep_mem hx
  have h : x - S.classRep A ⟨β, b⟩ ∈ maximalIdeal A • wordLattice A S.F S.u :=
    Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β) hb
  exact ⟨⟨β, b⟩, h, fun n hn => eq_of_classRep_sub_mem_smul_wordLattice hpA hu (by
    simpa using sub_mem h hn)⟩

/-- **The vector `u` is the only word killed by every `Eᵢ`.** Let every parameter be the image of an
element of the maximal ideal `𝔪` of the local ring `A`, which acts on `V` through `K`. Then a word
in the operators `Fᵢ` is `u` if and only if every `Eᵢ` maps it to zero modulo `𝔪`. -/
theorem IsWord.eq_u_iff {β : I →₀ ℕ} {x : V} (hx : S.IsWord β x) :
    x = S.u ↔ ∀ i, S.E i x ∈ maximalIdeal A • wordLattice A S.F S.u := by
  constructor
  · rintro rfl i
    rw [E_eq_zero_of_apply_eq_zero (β := 0) rfl S.u_mem_piece]
    exact zero_mem _
  · intro h
    rcases eq_or_ne S.u 0 with hu | hu
    · have h0 := hx.mem_contentWordLattice (A := A)
      simp only [hu, contentWordLattice_zero_vector, Submodule.mem_bot] at h0
      rw [h0, hu]
    have hc : x ∈ S.classes A β := hx.mem_contentWordClasses
    have h0 : β = 0 := eq_zero_of_forall_E_mem hpA hu hc fun i γ hγ => by
      subst hγ
      exact (mem_smul_wordLattice_iff (mem_piece_of_mem_lattice (E_mem_lattice hpA i
        (mem_contentWordLattice_of_mem_contentWordClasses hc)))).1 (h i)
    subst h0
    exact isOperatorWord_zero.1 hx

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`,
which acts on `V` through `K`. Then a chosen word is `u` if and only if every `Eᵢ` maps it to zero
modulo `𝔪`. -/
theorem classRep_eq_u_iff (n : Σ β, S.ClassIndex A β) : S.classRep A n = S.u ↔
    ∀ i, S.E i (S.classRep A n) ∈ maximalIdeal A • wordLattice A S.F S.u :=
  IsWord.eq_u_iff hpA (isOperatorWord_contentWordClassRep n)

end BosonSystem

end TauCeti
