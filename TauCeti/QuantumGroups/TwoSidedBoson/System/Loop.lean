/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.System.Stable
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.Nakayama
import TauCeti.Data.Finsupp.AddSingle
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# The crystal lattice of a two-sided boson system

Let `S` be a `TauCeti.BosonSystem` and let `A` be a local ring with maximal ideal `𝔪` mapping to the
base field, such that every parameter of `S` is the image of an element of `𝔪`. This file proves, by
one induction on the degree, that the lattices spanned by the words in the operators `Fᵢ` and the
classes of these words modulo `𝔪` behave like Kashiwara's `(L(∞), B(∞))`:

1. the lattices and the classes built from the operators `Fᵢ` and from the operators `Fᵢ'` agree;
2. the raising operators `Eᵢ` and `Eᵢ'` preserve the lattices;
3. modulo `𝔪`, a raising operator sends a class to zero or to a class, from which the lowering
   operator recovers the first class;
4. for every index `i`, each class is congruent to a vector `l^(n-s) κ_s` of the string of a
   primitive vector of a lattice.

The first step writes a word `Fᵢ w` as `Fₖ' y` modulo `𝔪`. For `k ≠ i` the operators commute; for
`k = i` this is the comparison of the left and the right strings of a primitive vector in
`TauCeti.QuantumGroups.TwoSidedBoson.Lattice`.

This is not Kashiwara's grand loop: it uses the two sides of the half algebra in place of the
highest-weight modules `V(λ)` and their tensor products.

## Main results

In all of them the parameters are images of elements of `𝔪`.

* `TauCeti.BosonSystem.lattice_flip`, `TauCeti.BosonSystem.classes_flip`: the two sides give the
  same lattices and the same classes.
* `TauCeti.BosonSystem.E_mem_lattice`, `TauCeti.BosonSystem.flipE_mem_lattice`: the lattices are
  stable under the raising operators.
* `TauCeti.BosonSystem.E_mem_smul_lattice_or`, `TauCeti.BosonSystem.flipE_mem_smul_lattice_or`: the
  raising operators on the classes.
* `TauCeti.BosonSystem.exists_stringVec_sub_mem`: the classes as members of strings.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §4, for the original induction.
-/

public section

namespace TauCeti

namespace BosonSystem

open Finsupp _root_.IsLocalRing TwoSidedBoson

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem lt_add_single (γ : I →₀ ℕ) (i : I) : γ < γ + single i 1 :=
  lt_add_of_pos_right γ (pos_iff_ne_zero.2 (single_ne_zero.2 one_ne_zero))

private theorem adString_flip_boson (S : BosonSystem I K V) (i : I) (c : V) (s : ℕ) :
    (S.flip.boson i).adString c s = (S.boson i).flip.adString c s := by
  induction s with
  | zero => simp only [adString_zero]
  | succ s ih =>
    simp only [adString_succ, ih, flip_param, flip_boson_mulLeft, flip_boson_mulRight,
      flip_boson_scale, flip_mulLeft, flip_mulRight, flip_scale]

private theorem stringVec_flip_boson (S : BosonSystem I K V) (i : I) (c : V) (n s : ℕ) :
    (S.flip.boson i).stringVec c n s = (S.boson i).flip.stringVec c n s := by
  rcases le_or_gt s n with h | h
  · simp only [stringVec_of_le h, dividedLeft_apply, adString_flip_boson, flip_param,
      flip_boson_mulLeft, flip_mulLeft]
  · simp only [stringVec_of_lt h]

/-- The statement of the induction in degree `β`. -/
private structure IsLoopStep (S : BosonSystem I K V) (A : Type*) [CommRing A] [IsLocalRing A]
    [Module A V] (β : I →₀ ℕ) : Prop extends IsStable S A β where
  classes_flip : S.flip.classes A β = S.classes A β
  E_classes {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.classes A β) :
    S.E i x ∈ maximalIdeal A • S.lattice A γ ∨
      S.E i x ∈ S.classes A γ ∧ S.F i (S.E i x) - x ∈ maximalIdeal A • S.lattice A β
  flipE_classes {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.classes A β) :
    S.flipE i x ∈ maximalIdeal A • S.lattice A γ ∨
      S.flipE i x ∈ S.classes A γ ∧ S.flipF i (S.flipE i x) - x ∈ maximalIdeal A • S.lattice A β
  exists_string (i : I) {x : V} (hx : x ∈ S.classes A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.boson i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.boson i).stringVec c n s ∈ maximalIdeal A • S.lattice A β

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]

omit [Algebra A K] [IsScalarTower A K V] in
private theorem isStable_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hsβ : IsStable S A β) (γ : I →₀ ℕ) (hγ : γ ≤ β) : IsStable S A γ :=
  hγ.eq_or_lt.elim (fun h => h ▸ hsβ) fun h => (hP γ h).toIsStable

omit [IsLocalRing A] in
/-- `IsStable.flipF_mem` with a variable for the larger degree. -/
private theorem flipF_mem_of_eq {β γ : I →₀ ℕ} {i : I} (hsβ : IsStable S A β)
    (hsγ : IsStable S A γ) (hβ : β = γ + single i 1) {x : V} (hx : x ∈ S.lattice A γ) :
    S.flipF i x ∈ S.lattice A β := by
  subst hβ
  exact hsβ.flipF_mem hsγ hx

variable (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

/-- `stringLattice_le_lattice` with a variable for the larger degree. -/
private theorem stringLattice_le_of_eq {β γ : I →₀ ℕ} {i : I} {n m : ℕ} {c : V}
    (hst : ∀ κ ≤ β, IsStable S A κ) (hβ : β = γ + single i n) (hc : c ∈ S.lattice A γ)
    (hprim : (S.boson i).IsPrimitive m c) :
    stringLattice A (S.boson i) m c n ≤ S.lattice A β := by
  subst hβ
  exact stringLattice_le_lattice (hpA i) hst hc hprim

/-! ### Step 1: the lattices and classes of the two sides agree -/

/-- Exchange of the lowering operators of one index on a class: `F F' x` is congruent to `F' F x` or
to `F' F' x`, modulo the sum of the lattices of the two sides. -/
private theorem F_flipF_classes {β γ δ : I →₀ ℕ} {i : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single i 1) (hγ : γ = δ + single i 1) {x : V} (hx : x ∈ S.classes A δ) :
    S.F i (S.flipF i x) - S.flipF i (S.F i x) ∈
        maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) ∨
      S.F i (S.flipF i x) - S.flipF i (S.flipF i x) ∈
        maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ i
  have hδβ : δ < β := (hγ ▸ lt_add_single δ i : δ < γ).trans hγβ
  obtain ⟨η, n, s, m, c, hδ, hc, hprim, -, -, hcong⟩ := (hP δ hδβ).exists_string i hx
  have hX := stringLattice_succ_le_sup (hpA i) (hP γ hγβ).lattice_flip hprim
    (stringLattice_le_of_eq hpA (fun κ hκ => (hP κ (hκ.trans_lt hγβ)).toIsStable)
      (n := n + 1) (by rw [hγ, hδ, single_add, add_assoc]) hc hprim)
  rw [← hβ] at hX
  have hF (y : V) (hy : y ∈ S.lattice A δ) : S.F i y ∈ S.lattice A γ :=
    hγ ▸ apply_mem_contentWordLattice i hy
  have hF' (y : V) (hy : y ∈ S.lattice A δ) : S.flipF i y ∈ S.lattice A γ :=
    flipF_mem_of_eq (hP γ hγβ).toIsStable (hP δ hδβ).toIsStable hγ hy
  have hG (y : V) (hy : y ∈ S.lattice A γ) : S.F i y ∈ S.lattice A β ⊔ S.flip.lattice A β :=
    Submodule.mem_sup_left (hβ ▸ apply_mem_contentWordLattice i hy)
  have hG' (y : V) (hy : y ∈ S.lattice A γ) :
      S.flipF i y ∈ S.lattice A β ⊔ S.flip.lattice A β :=
    Submodule.mem_sup_right (hβ ▸ flipF_mem_lattice_flip i ((hP γ hγβ).lattice_flip ▸ hy))
  have h1 := Submodule.map_mem_smul hG (Submodule.map_mem_smul hF' hcong)
  have h2 := Submodule.map_mem_smul hG' (Submodule.map_mem_smul hF hcong)
  have h3 := Submodule.map_mem_smul hG' (Submodule.map_mem_smul hF' hcong)
  simp only [map_sub] at h1 h2 h3
  refine ((S.isStringOperators i).F_flipF_stringVec_sub_mem_or (hpA i) hprim
    ((S.isStringOperators i).adString_eq_zero (S.isAdLocallyNilpotentOnKer i) hprim)
    (S.flip_isStringOperators i) n s).imp
      (fun h => ?_) (fun h => ?_)
  · convert add_mem (smul_mono_right _ hX h) (sub_mem h1 h2) using 1
    abel
  · convert add_mem (smul_mono_right _ hX h) (sub_mem h1 h3) using 1
    abel

/-- The exchange lemma: the image of a word under `Fᵢ` is congruent to the image of a class under
some `Fₖ'`. -/
private theorem exists_flipF_of_isWord {β γ : I →₀ ℕ} {i : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single i 1) {w : V} (hw : S.IsWord γ w) :
    ∃ k δ y, β = δ + single k 1 ∧ y ∈ S.classes A δ ∧
      S.F i w - S.flipF k y ∈ maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ i
  rcases eq_or_ne γ 0 with rfl | hγ
  · obtain rfl := isOperatorWord_zero.1 hw
    refine ⟨i, 0, S.u, hβ, IsOperatorWord.nil.mem_contentWordClasses, ?_⟩
    have hprim : (S.boson i).IsPrimitive (0 : ℕ) S.u := S.isPrimitive_u i
    have h1 := (S.flip_isStringOperators i).flipF_stringVec_sub_mem (hpA i) hprim
      ((S.isStringOperators i).adString_eq_zero (S.isAdLocallyNilpotentOnKer i) hprim) 0 0
    rw [ite_eq_right (lt_irrefl 0), ← (S.isStringOperators i).F_stringVec hprim.removeLeft_eq_zero
      le_rfl, stringVec_self, adString_zero] at h1
    have h2 := stringLattice_succ_le_sup (hpA i) (hP 0 hγβ).lattice_flip hprim
      (stringLattice_le_of_eq hpA (fun κ hκ => (hP κ (hκ.trans_lt hγβ)).toIsStable)
        (n := 0) (by simp) IsOperatorWord.nil.mem_contentWordLattice hprim)
    rw [← hβ] at h2
    simpa using neg_mem (smul_mono_right (maximalIdeal A) h2 h1)
  · obtain ⟨k, δ, y, hγ', hy, hcong⟩ :=
      exists_sub_apply_mem_of_mem_contentWordClasses (F := S.flip.F) hγ
      ((hP γ hγβ).classes_flip.ge hw.mem_contentWordClasses)
    have hδβ : δ < β := (hγ' ▸ lt_add_single δ k : δ < γ).trans hγβ
    have hyc : y ∈ S.classes A δ := (hP δ hδβ).classes_flip.le hy.mem_contentWordClasses
    rw [flip_F] at hcong
    replace hcong : w - S.flipF k y ∈ maximalIdeal A • S.flip.lattice A γ := hcong
    rw [(hP γ hγβ).lattice_flip] at hcong
    have h1 := apply_mem_smul_contentWordLattice i hcong
    rw [← hβ, map_sub] at h1
    replace h1 := smul_mono_right (maximalIdeal A)
      (le_sup_left : S.lattice A β ≤ S.lattice A β ⊔ S.flip.lattice A β) h1
    rcases eq_or_ne i k with rfl | hk
    · rcases F_flipF_classes hpA hP hβ hγ' hyc with h | h
      · exact ⟨i, γ, S.F i y, hβ, hγ' ▸ apply_mem_contentWordClasses i hyc,
          by simpa using add_mem h1 h⟩
      · refine ⟨i, γ, S.flipF i y, hβ, ?_, by simpa using add_mem h1 h⟩
        rw [← (hP γ hγβ).classes_flip, hγ']
        exact flipF_mem_classes_flip i hy.mem_contentWordClasses
    · rw [S.F_flipF hk] at h1
      exact ⟨k, δ + single i 1, S.F i y, by rw [hβ, hγ', add_right_comm],
        apply_mem_contentWordClasses i hyc, h1⟩

/-- Half of the equality of the two lattices, modulo the maximal ideal. -/
private theorem lattice_le_flip_sup {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.lattice A β ≤ S.flip.lattice A β ⊔
      maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
  refine contentWordLattice_le_iff.2 fun w hw => ?_
  rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨rfl, rfl⟩ | ⟨i, γ, v, hβ, hv, rfl⟩
  · refine Submodule.mem_sup_left ?_
    rw [← S.flip_u]
    exact IsOperatorWord.nil.mem_contentWordLattice
  · obtain ⟨k, δ, y, hδ, hy, h⟩ := exists_flipF_of_isWord hpA hP hβ hv
    rw [← (hP δ (hδ ▸ lt_add_single δ k)).classes_flip] at hy
    have h1 := flipF_mem_lattice_flip k (mem_contentWordLattice_of_mem_contentWordClasses hy)
    rw [← hδ] at h1
    simpa using add_mem (Submodule.mem_sup_right h) (Submodule.mem_sup_left h1)

/-- The statement of the induction is symmetric in the two sides. -/
private theorem IsLoopStep.flip {β : I →₀ ℕ} (hP : ∀ γ ≤ β, IsLoopStep S A γ) :
    IsLoopStep S.flip A β where
  toIsStable := isStable_flip_of_forall_le fun γ hγ => (hP γ hγ).toIsStable
  classes_flip := by rw [flip_flip, (hP β le_rfl).classes_flip]
  E_classes {i γ x} h hx := by
    have hγ := hP γ (h ▸ le_self_add)
    rw [(hP β le_rfl).classes_flip] at hx
    rw [hγ.classes_flip, hγ.lattice_flip, (hP β le_rfl).lattice_flip, flip_E, flip_F]
    exact (hP β le_rfl).flipE_classes h hx
  flipE_classes {i γ x} h hx := by
    have hγ := hP γ (h ▸ le_self_add)
    rw [(hP β le_rfl).classes_flip] at hx
    rw [hγ.classes_flip, hγ.lattice_flip, (hP β le_rfl).lattice_flip, flip_flipE, flip_flipF]
    exact (hP β le_rfl).E_classes h hx
  exists_string i x hx := by
    rw [(hP β le_rfl).classes_flip] at hx
    obtain ⟨γ, n, s, m, c, hβ, hc, hprim, hsm, hsn, h⟩ := (hP β le_rfl).exists_string i hx
    have hm := (S.isStringOperators i).adString_eq_zero (S.isAdLocallyNilpotentOnKer i) hprim
    have hΛ := stringLattice_le_of_eq hpA (fun κ hκ => (hP κ hκ).toIsStable) hβ hc hprim
    have h1 := flip_stringVec_sub_mem (hpA i) hprim.flip (flip_adString_eq_zero hprim hm) hsm hsn
    rw [stringLattice_flip (hpA i) hprim hm, TwoSidedBoson.flip_flip] at h1
    refine ⟨γ, n, min (n - s) (m - s), m, c, hβ, ?_, ?_, by omega, by omega, ?_⟩
    · rwa [(hP γ (hβ ▸ le_self_add)).lattice_flip]
    · exact ⟨by simpa using hprim.removeRight_eq_zero, by simpa using hprim.removeLeft_eq_zero,
        by simpa using hprim.scale_eq⟩
    · rw [(hP β le_rfl).lattice_flip, stringVec_flip_boson]
      simpa only [sub_add_sub_cancel] using add_mem h (smul_mono_right _ hΛ h1)

private theorem isLoopStep_flip_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ)
    (γ : I →₀ ℕ) (hγ : γ < β) : IsLoopStep S.flip A γ :=
  IsLoopStep.flip hpA fun κ hκ => hP κ (hκ.trans_lt hγ)

omit [Module A V] [IsScalarTower A K V] in
private theorem param_flip_mem (i : I) :
    S.flip.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  simpa only [flip_param] using hpA i

/-- Step 1 for the lattices, by Nakayama's lemma. -/
private theorem lattice_flip_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.flip.lattice A β = S.lattice A β := by
  have h1 := lattice_le_flip_sup hpA hP
  have h2 := lattice_le_flip_sup (param_flip_mem hpA) (isLoopStep_flip_of_forall_lt hpA hP)
  rw [flip_flip, sup_comm (S.flip.lattice A β)] at h2
  have hfg : (S.lattice A β ⊔ S.flip.lattice A β).FG :=
    (fg_contentWordLattice β).sup (fg_contentWordLattice β)
  have hJ := (ringJacobson_eq_maximalIdeal A).ge
  have h3 := Submodule.le_of_le_smul_of_le_jacobson hfg hJ (sup_le h1 le_sup_left)
  have h4 := Submodule.le_of_le_smul_of_le_jacobson hfg hJ (sup_le le_sup_left h2)
  exact (le_sup_right.trans h4).antisymm (le_sup_left.trans h3)

private theorem classes_subset_flip {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.classes A β ⊆ S.flip.classes A β := by
  have hL : contentWordLattice A S.flip.F S.flip.u β = contentWordLattice A S.F S.u β :=
    lattice_flip_of_forall_lt hpA hP
  intro x hx
  obtain ⟨w, hw, hx⟩ := mem_contentWordClasses.1 hx
  rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨rfl, rfl⟩ | ⟨i, γ, v, hβ, hv, rfl⟩
  · exact mem_contentWordClasses.2 ⟨S.u, by simp, by rwa [hL]⟩
  · obtain ⟨k, δ, y, hδ, hy, h⟩ := exists_flipF_of_isWord hpA hP hβ hv
    rw [lattice_flip_of_forall_lt hpA hP, sup_idem] at h
    rw [← (hP δ (hδ ▸ lt_add_single δ k)).classes_flip] at hy
    have h1 := flipF_mem_classes_flip k hy
    rw [← hδ] at h1
    refine mem_contentWordClasses_of_sub_mem h1 ?_
    rw [hL]
    simpa using add_mem hx h

/-- Step 1 for the classes. -/
private theorem classes_flip_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.flip.classes A β = S.classes A β := by
  refine subset_antisymm ?_ (classes_subset_flip hpA hP)
  simpa only [flip_flip] using
    classes_subset_flip (param_flip_mem hpA) (isLoopStep_flip_of_forall_lt hpA hP)

/-! ### Step 2: the raising operators preserve the lattices -/

private theorem E_mem_of_forall_lt {β γ : I →₀ ℕ} {j : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) {x : V} (hx : x ∈ S.lattice A β) : S.E j x ∈ S.lattice A γ := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  rw [← lattice_flip_of_forall_lt hpA hP] at hx
  have key : S.flip.lattice A β ≤ (S.lattice A γ).comap ((S.E j).restrictScalars A) := by
    refine contentWordLattice_le_iff.2 fun w hw => ?_
    rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨h, -⟩ | ⟨k, δ, v, hδ, hv, rfl⟩
    · exact absurd (h ▸ hγβ) not_lt_zero
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, flip_F]
    have hδβ : δ < β := hδ ▸ lt_add_single δ k
    have hvL : v ∈ S.lattice A δ := (hP δ hδβ).lattice_flip.le hv.mem_contentWordLattice
    rcases eq_or_ne j k with rfl | hk
    · obtain rfl : γ = δ := add_right_cancel (hβ.symm.trans hδ)
      exact E_flipF_mem_lattice_of_isStable (hpA j)
        (fun κ hκ => (hP κ (hκ.trans_lt hγβ)).toIsStable) hvL
    · obtain ⟨η, hη, hη'⟩ := Finsupp.exists_eq_add_single_of_add_single_eq hk (hβ.symm.trans hδ)
      have hηβ : η < β := (hη' ▸ lt_add_single η j : η < δ).trans hδβ
      rw [S.E_flipF hk]
      exact flipF_mem_of_eq (hP γ hγβ).toIsStable (hP η hηβ).toIsStable hη
        ((hP δ hδβ).E_mem hη' hvL)
  simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply] using key hx

private theorem isStable_of_forall_isLoopStep {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    IsStable S A β where
  lattice_flip := lattice_flip_of_forall_lt hpA hP
  E_mem h hx := E_mem_of_forall_lt hpA hP h hx
  flipE_mem {i γ x} h hx := by
    rw [← (hP γ (h ▸ lt_add_single γ i)).lattice_flip, ← flip_E]
    rw [← lattice_flip_of_forall_lt hpA hP] at hx
    exact E_mem_of_forall_lt (param_flip_mem hpA) (isLoopStep_flip_of_forall_lt hpA hP) h hx

/-! ### Step 3: the raising operators on the classes -/

omit [Algebra A K] hpA in
/-- Step 3 for `Fⱼ' v`, when `v ≡ y` and `Fⱼ' y ≡ Fⱼ y`. -/
private theorem E_flipF_classes_of_sub_mem [Algebra A K] [IsScalarTower A K V] {β γ : I →₀ ℕ}
    {j : I} (hst : ∀ κ ≤ β, IsStable S A κ) (hβ : β = γ + single j 1) {v y : V}
    (hv : v ∈ S.classes A γ)
    (hd : v - y ∈ maximalIdeal A • S.lattice A γ)
    (h : S.flipF j y - S.F j y ∈ maximalIdeal A • S.lattice A β) :
    S.E j (S.flipF j v) ∈ S.classes A γ ∧
      S.F j (S.E j (S.flipF j v)) - S.flipF j v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hE (x : V) (hx : x ∈ S.lattice A β) : S.E j x ∈ S.lattice A γ :=
    (hst β le_rfl).E_mem hβ hx
  have a1 := Submodule.map_mem_smul
    (fun x hx => flipF_mem_of_eq (hst β le_rfl) (hst γ hγβ.le) hβ hx) hd
  have a3 := Submodule.map_mem_smul hE a1
  have h2 := Submodule.map_mem_smul hE h
  simp only [map_sub] at a1 a3
  rw [map_sub, E_F_eq_self] at h2
  have h3 : S.E j (S.flipF j v) - v ∈ maximalIdeal A • S.lattice A γ := by
    convert sub_mem (add_mem a3 h2) hd using 1
    abel
  refine ⟨mem_contentWordClasses_of_sub_mem hv h3, ?_⟩
  have h4 := apply_mem_smul_contentWordLattice j (add_mem h3 hd)
  rw [← hβ, sub_add_sub_cancel, map_sub] at h4
  convert sub_mem (sub_mem h4 h) a1 using 1
  abel

/-- Step 3 for `Fⱼ' v`, when `v ≡ y` and `Eⱼ Fⱼ' y ≡ Fⱼ' Eⱼ y`. -/
private theorem E_flipF_classes_of_comm {β γ κ : I →₀ ℕ} {j : I}
    (hP : ∀ γ < β, IsLoopStep S A γ) (hβ : β = γ + single j 1) (hγ : γ = κ + single j 1) {v y : V}
    (hv : v ∈ S.classes A γ) (hd : v - y ∈ maximalIdeal A • S.lattice A γ)
    (h1 : S.E j (S.flipF j y) - S.flipF j (S.E j y) ∈ maximalIdeal A • S.lattice A γ)
    (h2 : S.E j y = 0 ∨
      S.F j (S.flipF j (S.E j y)) - S.flipF j y ∈ maximalIdeal A • S.lattice A β) :
    S.E j (S.flipF j v) ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j (S.flipF j v) ∈ S.classes A γ ∧
        S.F j (S.E j (S.flipF j v)) - S.flipF j v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hκβ : κ < β := (hγ ▸ lt_add_single κ j : κ < γ).trans hγβ
  have hsβ := isStable_of_forall_isLoopStep hpA hP
  have hsγ := (hP γ hγβ).toIsStable
  have hF (x : V) (hx : x ∈ S.lattice A γ) : S.F j x ∈ S.lattice A β :=
    hβ ▸ apply_mem_contentWordLattice j hx
  have hG (x : V) (hx : x ∈ S.lattice A κ) : S.flipF j x ∈ S.lattice A γ :=
    flipF_mem_of_eq hsγ (hP κ hκβ).toIsStable hγ hx
  have a1 := Submodule.map_mem_smul (fun x hx => flipF_mem_of_eq hsβ hsγ hβ hx) hd
  have a3 := Submodule.map_mem_smul (fun x hx => hsβ.E_mem hβ hx) a1
  have b1 := Submodule.map_mem_smul (fun x hx => hsγ.E_mem hγ hx) hd
  have b2 := Submodule.map_mem_smul hG b1
  have b3 := Submodule.map_mem_smul hF b2
  simp only [map_sub] at a1 a3 b1 b2 b3
  have h3 : S.E j (S.flipF j v) - S.flipF j (S.E j v) ∈ maximalIdeal A • S.lattice A γ := by
    convert sub_mem (add_mem a3 h1) b2 using 1
    abel
  have left_of (h : S.E j v ∈ maximalIdeal A • S.lattice A κ) :
      S.E j (S.flipF j v) ∈ maximalIdeal A • S.lattice A γ := by
    simpa using add_mem h3 (Submodule.map_mem_smul hG h)
  rcases (hP γ hγβ).E_classes hγ hv with h | ⟨h, -⟩
  · exact Or.inl (left_of h)
  rcases h2 with h2 | h2
  · rw [h2, sub_zero] at b1
    exact Or.inl (left_of b1)
  have h4 : S.flipF j (S.E j v) ∈ S.classes A γ := by
    rw [← (hP κ hκβ).classes_flip] at h
    rw [← (hP γ hγβ).classes_flip, hγ]
    exact flipF_mem_classes_flip j h
  refine Or.inr ⟨mem_contentWordClasses_of_sub_mem h4 h3, ?_⟩
  have h5 := Submodule.map_mem_smul hF h3
  rw [map_sub] at h5
  convert sub_mem (add_mem (add_mem h5 b3) h2) a1 using 1
  abel

/-- Step 3 for a class `Fⱼ' v`. -/
private theorem E_flipF_classes {β γ : I →₀ ℕ} {j : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) {v : V} (hv : v ∈ S.classes A γ) :
    S.E j (S.flipF j v) ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j (S.flipF j v) ∈ S.classes A γ ∧
        S.F j (S.E j (S.flipF j v)) - S.flipF j v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hsβ := isStable_of_forall_isLoopStep hpA hP
  have hst := isStable_of_forall_lt hP hsβ
  obtain ⟨η, n, s, m, c, hγ, hc, hprim, hsm, -, hd⟩ := (hP γ hγβ).exists_string j hv
  have hm := (S.isStringOperators j).adString_eq_zero (S.isAdLocallyNilpotentOnKer j) hprim
  have hΛ : stringLattice A (S.boson j) m c n ≤ S.lattice A γ :=
    stringLattice_le_of_eq hpA (fun κ hκ => hst κ (hκ.trans hγβ.le)) hγ hc hprim
  have hΛ' : stringLattice A (S.boson j) m c (n + 1) ≤ S.lattice A β :=
    stringLattice_le_of_eq hpA hst (by rw [hβ, hγ, single_add, add_assoc]) hc hprim
  have caseA h := Or.inr (a := S.E j (S.flipF j v) ∈ maximalIdeal A • S.lattice A γ)
    (E_flipF_classes_of_sub_mem hst hβ hv hd
      (smul_mono_right _ hΛ' h))
  rcases n with _ | n
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [stringVec_self, adString_zero] at hd caseA
      rcases (S.isStringOperators j).E_flipF_sub_mem_or (hpA j) hprim hm
        (S.flip_isStringOperators j) with h | h
      · exact caseA h
      · have a3 := Submodule.map_mem_smul (fun x hx => hsβ.E_mem hβ hx)
          (Submodule.map_mem_smul (fun x hx => flipF_mem_of_eq hsβ (hst γ hγβ.le) hβ hx) hd)
        rw [map_sub, map_sub] at a3
        left
        simpa using add_mem a3 (smul_mono_right (maximalIdeal A) hΛ h)
    · exact caseA (by simp [stringVec_of_lt hs])
  · rcases (S.isStringOperators j).E_flipF_stringVec_succ_sub_mem_or (hpA j) hprim hm
      (S.flip_isStringOperators j) n s with h | ⟨h1, h2⟩
    · exact caseA h
    · exact E_flipF_classes_of_comm hpA hP hβ (by rw [hγ, single_add, add_assoc]) hv hd
        (smul_mono_right _ hΛ h1) (h2.imp_right fun h => smul_mono_right _ hΛ' h)

/-- Step 3 for a word `Fₖ' v`. -/
private theorem E_flipF_isWord {β γ δ : I →₀ ℕ} {j k : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) (hδ : β = δ + single k 1) {v : V} (hv : v ∈ S.classes A δ) :
    S.E j (S.flipF k v) ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j (S.flipF k v) ∈ S.classes A γ ∧
        S.F j (S.E j (S.flipF k v)) - S.flipF k v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hδβ : δ < β := hδ ▸ lt_add_single δ k
  rcases eq_or_ne j k with rfl | hk
  · obtain rfl : γ = δ := add_right_cancel (hβ.symm.trans hδ)
    exact E_flipF_classes hpA hP hβ hv
  obtain ⟨η, hη, hη'⟩ := Finsupp.exists_eq_add_single_of_add_single_eq hk (hβ.symm.trans hδ)
  have hηβ : η < β := (hη' ▸ lt_add_single η j : η < δ).trans hδβ
  rw [S.E_flipF hk]
  refine ((hP δ hδβ).E_classes hη' hv).imp (fun h => ?_) (fun h => ⟨?_, ?_⟩)
  · exact Submodule.map_mem_smul
      (fun y hy => flipF_mem_of_eq (hP γ hγβ).toIsStable (hP η hηβ).toIsStable hη hy) h
  · rw [← (hP γ hγβ).classes_flip, hη]
    exact flipF_mem_classes_flip k ((hP η hηβ).classes_flip ▸ h.1)
  · rw [S.F_flipF hk, ← map_sub]
    exact Submodule.map_mem_smul (fun y hy =>
      flipF_mem_of_eq (isStable_of_forall_isLoopStep hpA hP) (hP δ hδβ).toIsStable hδ hy) h.2

/-- Step 3 for all classes. -/
private theorem E_classes_of_forall_lt {β γ : I →₀ ℕ} {j : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) {x : V} (hx : x ∈ S.classes A β) :
    S.E j x ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j x ∈ S.classes A γ ∧ S.F j (S.E j x) - x ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hsβ := isStable_of_forall_isLoopStep hpA hP
  rw [← classes_flip_of_forall_lt hpA hP] at hx
  obtain ⟨k, δ, v, hδ, hv, hcong⟩ :=
    exists_sub_apply_mem_of_mem_contentWordClasses (F := S.flip.F) hγβ.ne_bot hx
  rw [flip_F] at hcong
  replace hcong : x - S.flipF k v ∈ maximalIdeal A • S.flip.lattice A β := hcong
  rw [hsβ.lattice_flip] at hcong
  have e1 := Submodule.map_mem_smul (fun x hx => hsβ.E_mem hβ hx) hcong
  have e2 := apply_mem_smul_contentWordLattice j e1
  rw [← hβ] at e2
  simp only [map_sub] at e1 e2
  refine (E_flipF_isWord hpA hP hβ hδ ((hP δ (hδ ▸ lt_add_single δ k)).classes_flip.le
    hv.mem_contentWordClasses)).imp (fun h => by simpa using add_mem e1 h) fun h => ⟨?_, ?_⟩
  · exact mem_contentWordClasses_of_sub_mem h.1 e1
  · convert sub_mem (add_mem e2 h.2) hcong using 1
    abel

/-! ### Step 4: the classes as members of strings -/

/-- If `x ≡ Fᵢ' v` for a class `v` that is congruent to a member of a string, then so is `x`. -/
private theorem exists_string_of_flipF {β γ : I →₀ ℕ} {i : I} (hst : ∀ κ ≤ β, IsStable S A κ)
    (hγ : IsLoopStep S A γ) (hβ : β = γ + single i 1) {x v : V} (hv : v ∈ S.classes A γ)
    (hx : S.flipF i v - x ∈ maximalIdeal A • S.lattice A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.boson i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.boson i).stringVec c n s ∈ maximalIdeal A • S.lattice A β := by
  obtain ⟨δ, n, s, m, c, hδ, hc, hprim, hsm, hsn, h⟩ := hγ.exists_string i hv
  have hβδ : β = δ + single i (n + 1) := by rw [hβ, hδ, single_add, add_assoc]
  have h1 := Submodule.map_mem_smul
    (fun y hy => flipF_mem_of_eq (hst β le_rfl) hγ.toIsStable hβ hy) h
  have h2 := smul_mono_right (maximalIdeal A)
    (stringLattice_le_of_eq hpA hst hβδ hc hprim)
    ((S.flip_isStringOperators i).flipF_stringVec_sub_mem (hpA i) hprim
      ((S.isStringOperators i).adString_eq_zero (S.isAdLocallyNilpotentOnKer i) hprim) n s)
  refine ⟨δ, n + 1, if n < m then s + 1 else s, m, c, hβδ, hc, hprim, by split_ifs <;> omega,
    by split_ifs <;> omega, ?_⟩
  rw [map_sub] at h1
  convert sub_mem (add_mem h1 h2) hx using 1
  abel

private theorem exists_string_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) (i : I)
    {x : V} (hx : x ∈ S.classes A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.boson i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.boson i).stringVec c n s ∈ maximalIdeal A • S.lattice A β := by
  have hxL := mem_contentWordLattice_of_mem_contentWordClasses hx
  by_cases hi : β i = 0
  · obtain ⟨m, hm⟩ :=
      exists_isPrimitive_of_apply_eq_zero hi (mem_piece_of_mem_lattice hxL)
    exact ⟨β, 0, 0, m, x, by simp, hxL, hm, Nat.zero_le _, le_rfl, by simp⟩
  obtain ⟨γ, hβ⟩ : ∃ γ, β = γ + single i 1 := ⟨β - single i 1,
    (Finsupp.sub_add_single_one_cancel hi).symm⟩
  have hγβ : γ < β := hβ ▸ lt_add_single γ i
  have hsβ := isStable_of_forall_isLoopStep hpA hP
  have hst := isStable_of_forall_lt hP hsβ
  rcases E_classes_of_forall_lt hpA hP hβ hx with hE | ⟨hE, hFE⟩
  · have hx' := hx
    rw [← classes_flip_of_forall_lt hpA hP] at hx'
    have h := E_classes_of_forall_lt (param_flip_mem hpA) (isLoopStep_flip_of_forall_lt hpA hP)
      hβ hx'
    rw [(hP γ hγβ).lattice_flip, (hP γ hγβ).classes_flip, hsβ.lattice_flip, flip_E, flip_F] at h
    rcases h with hE' | ⟨hE', hFE'⟩
    · subst hβ
      obtain ⟨m, c, hprim, hc, h⟩ := exists_isPrimitive_sub_mem (hpA i) hst hxL hE hE'
      exact ⟨_, 0, 0, m, c, by simp, hc, hprim, Nat.zero_le _, le_rfl, by simpa using h⟩
    · exact exists_string_of_flipF hpA hst (hP γ hγβ) hβ hE' hFE'
  · obtain ⟨δ, n, s, m, c, hδ, hc, hprim, hsm, hsn, h⟩ := (hP γ hγβ).exists_string i hE
    have h1 := apply_mem_smul_contentWordLattice i h
    rw [← hβ, map_sub, (S.isStringOperators i).F_stringVec hprim.removeLeft_eq_zero hsn] at h1
    refine ⟨δ, n + 1, s, m, c, by rw [hβ, hδ, single_add, add_assoc], hc, hprim, hsm, by omega, ?_⟩
    convert sub_mem h1 hFE using 1
    abel

/-! ### The results in all degrees -/

private theorem isLoopStep (β : I →₀ ℕ) : IsLoopStep S A β := by
  induction β using WellFoundedLT.induction with
  | _ β hP =>
    exact {
      toIsStable := isStable_of_forall_isLoopStep hpA hP
      classes_flip := classes_flip_of_forall_lt hpA hP
      E_classes := fun h hx => E_classes_of_forall_lt hpA hP h hx
      flipE_classes := fun {i γ x} h hx => by
        have hγβ : γ < β := h ▸ lt_add_single γ i
        rw [← classes_flip_of_forall_lt hpA hP] at hx
        rw [← (hP γ hγβ).classes_flip, ← (hP γ hγβ).lattice_flip,
          ← lattice_flip_of_forall_lt hpA hP, ← flip_E, ← flip_F]
        exact E_classes_of_forall_lt (param_flip_mem hpA) (isLoopStep_flip_of_forall_lt hpA hP) h hx
      exists_string := fun i _ hx => exists_string_of_forall_lt hpA hP i hx }

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
the lattices of all degrees are stable. -/
theorem isStable (β : I →₀ ℕ) : IsStable S A β := (isLoopStep hpA β).toIsStable

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
**the words in the operators `Fᵢ` and the words in the operators `Fᵢ'` span the same lattices**. -/
theorem lattice_flip (β : I →₀ ℕ) : S.flip.lattice A β = S.lattice A β :=
  (isStable hpA β).lattice_flip

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
**the words in the operators `Fᵢ` and the words in the operators `Fᵢ'` have the same classes**. -/
theorem classes_flip (β : I →₀ ℕ) : S.flip.classes A β = S.classes A β :=
  (isLoopStep hpA β).classes_flip

variable {β : I →₀ ℕ} (i : I) {x : V}

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
**the lattices are stable under the raising operators `Eᵢ`**. -/
theorem E_mem_lattice (hx : x ∈ S.lattice A (β + single i 1)) : S.E i x ∈ S.lattice A β :=
  (isStable hpA _).E_mem rfl hx

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
the lattices are stable under the raising operators `Eᵢ'`. -/
theorem flipE_mem_lattice (hx : x ∈ S.lattice A (β + single i 1)) : S.flipE i x ∈ S.lattice A β :=
  (isStable hpA _).flipE_mem rfl hx

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
the lattices are stable under the lowering operators `Fᵢ'`. -/
theorem flipF_mem_lattice (hx : x ∈ S.lattice A β) : S.flipF i x ∈ S.lattice A (β + single i 1) :=
  (isStable hpA _).flipF_mem (isStable hpA β) hx

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
the operators `Fᵢ'` map classes to classes. -/
theorem flipF_mem_classes (hx : x ∈ S.classes A β) :
    S.flipF i x ∈ S.classes A (β + single i 1) := by
  rw [← classes_flip hpA] at hx ⊢
  exact flipF_mem_classes_flip i hx

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
`Eᵢ` preserves congruences modulo an ideal multiple of the lattices. -/
theorem E_mem_smul_lattice {J : Ideal A} (hx : x ∈ J • S.lattice A (β + single i 1)) :
    S.E i x ∈ J • S.lattice A β :=
  Submodule.map_mem_smul (fun _ => E_mem_lattice hpA i) hx

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
`Eᵢ'` preserves congruences modulo an ideal multiple of the lattices. -/
theorem flipE_mem_smul_lattice {J : Ideal A} (hx : x ∈ J • S.lattice A (β + single i 1)) :
    S.flipE i x ∈ J • S.lattice A β :=
  Submodule.map_mem_smul (fun _ => flipE_mem_lattice hpA i) hx

/-- Let every parameter be the image of an element of the maximal ideal of the local ring `A`. Then
`Fᵢ'` preserves congruences modulo an ideal multiple of the lattices. -/
theorem flipF_mem_smul_lattice {J : Ideal A} (hx : x ∈ J • S.lattice A β) :
    S.flipF i x ∈ J • S.lattice A (β + single i 1) :=
  Submodule.map_mem_smul (fun _ => flipF_mem_lattice hpA i) hx

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`.
Then, modulo `𝔪`, **the operator `Eᵢ` sends the class of `x` to zero or to a class**, and in the
second case `Fᵢ` recovers the class of `x`. -/
theorem E_mem_smul_lattice_or (hx : x ∈ S.classes A (β + single i 1)) :
    S.E i x ∈ maximalIdeal A • S.lattice A β ∨ S.E i x ∈ S.classes A β ∧
      S.F i (S.E i x) - x ∈ maximalIdeal A • S.lattice A (β + single i 1) :=
  (isLoopStep hpA _).E_classes rfl hx

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`.
Then, modulo `𝔪`, the operator `Eᵢ'` sends the class of `x` to zero or to a class, and in the second
case `Fᵢ'` recovers the class of `x`. -/
theorem flipE_mem_smul_lattice_or (hx : x ∈ S.classes A (β + single i 1)) :
    S.flipE i x ∈ maximalIdeal A • S.lattice A β ∨ S.flipE i x ∈ S.classes A β ∧
      S.flipF i (S.flipE i x) - x ∈ maximalIdeal A • S.lattice A (β + single i 1) :=
  (isLoopStep hpA _).flipE_classes rfl hx

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`.
Then every member of `S.classes A β` is congruent modulo `𝔪` to a vector `l^(n-s) κ_s` of the string
at `i` of a primitive vector `c` of a lattice. -/
theorem exists_stringVec_sub_mem (hx : x ∈ S.classes A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.boson i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.boson i).stringVec c n s ∈ maximalIdeal A • S.lattice A β :=
  (isLoopStep hpA β).exists_string i hx

/-- Let every parameter be the image of an element of the maximal ideal `𝔪` of the local ring `A`.
For `x` in `S.classes A β`, the vector `Fᵢ Fᵢ' x` is congruent modulo `𝔪` to `Fᵢ' Fᵢ x` or to
`Fᵢ' Fᵢ' x`. -/
theorem F_flipF_sub_mem_or (hx : x ∈ S.classes A β) :
    S.F i (S.flipF i x) - S.flipF i (S.F i x) ∈
        maximalIdeal A • S.lattice A (β + single i 1 + single i 1) ∨
      S.F i (S.flipF i x) - S.flipF i (S.flipF i x) ∈
        maximalIdeal A • S.lattice A (β + single i 1 + single i 1) := by
  simpa only [lattice_flip hpA, sup_idem] using
    F_flipF_classes hpA (fun γ _ => isLoopStep hpA γ) rfl rfl hx

end BosonSystem

end TauCeti
