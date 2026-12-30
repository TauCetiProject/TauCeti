/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.QuantumGroups.TwoSidedBoson.System.Classes
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.LinearIndependent.Quotient.SMul
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# The crystal basis of a two-sided boson system

Let `S` be a `TauCeti.BosonSystem` over a field `K` with `u ≠ 0`, whose vector space `V` is spanned
over `K` by the words `F_(i₁) ⋯ F_(iₙ) u`. Let `A` be a valuation ring with fraction field `K` that
acts on `V` through `K`, such that every parameter of `S` is the image of an element of its maximal
ideal `𝔪`. Choose one word in every class of words modulo `𝔪`. This file proves that the sum of the
lattices `L_β` and the chosen words form a crystal basis.

No bilinear form is used, and it is not assumed that the homogeneous parts are independent. The
chosen words of one degree are linearly independent modulo `𝔪` by
`TauCeti.BosonSystem.coeff_mem_of_sum_mem`. In a linear relation over `K` one coefficient divides
all others over `A`, and after division by it the relation contradicts the independence modulo `𝔪`.
The same argument shows that a combination of words of content `β ≠ 0` is zero if every `Eᵢ` kills
it, and an induction on the degree then gives that the words of different content are independent.

## Main definitions

* `TauCeti.BosonSystem.ClassIndex`: the classes of the words of content `β` modulo `𝔪`.
* `TauCeti.BosonSystem.classRep`: the family of the chosen words, indexed by the classes of all
  degrees.

## Main results

The first result holds for every commutative local ring `A` that acts on `V`. The others are for a
valuation ring `A` and parameters as above. That `u ≠ 0` is assumed in `linearIndependent_classRep`,
`isCrystalBasis` and `existsUnique_sub_classRep_mem`, and that the words span `V` over `K` only in
`isCrystalBasis`.

* `TauCeti.BosonSystem.span_range_classRep`: the chosen words span the sum of the lattices.
* `TauCeti.BosonSystem.eq_zero_of_forall_E_eq_zero`: a `K`-combination of words of content `β ≠ 0`
  that every `Eᵢ` kills is zero.
* `TauCeti.BosonSystem.iSupIndep_span_isWord`: the words of different content are independent.
* `TauCeti.BosonSystem.linearIndependent_classRep`: the chosen words are linearly independent over
  `K`.
* `TauCeti.BosonSystem.isCrystalBasis`: they form a crystal basis.
* `TauCeti.BosonSystem.existsUnique_sub_classRep_mem`: every vector of a class is congruent to
  exactly one of them.
* `TauCeti.BosonSystem.classRep_eq_u_iff`: `u` is the only one that every `Eᵢ` maps to zero modulo
  `𝔪`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonSystem

open Finset Finsupp _root_.IsLocalRing

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### The chosen words -/

section Index

variable (S : BosonSystem I K V) (A : Type*) [CommRing A] [IsLocalRing A] [Module A V]

/-- Congruence of the words of content `β` modulo the maximal ideal. -/
private def wordSetoid (β : I →₀ ℕ) : Setoid {x // S.IsWord β x} where
  r x y := (x : V) - y ∈ maximalIdeal A • S.lattice A β
  iseqv := ⟨fun x => by simp, fun {x y} h => by simpa using neg_mem h,
    fun {x y z} h h' => by simpa using add_mem h h'⟩

/-- The classes of the words of content `β` modulo the maximal ideal of the local ring `A`. -/
def ClassIndex (β : I →₀ ℕ) : Type _ := Quotient (S.wordSetoid A β)

/-- There are finitely many classes of given degree. -/
instance (β : I →₀ ℕ) : Finite (S.ClassIndex A β) :=
  have : Finite {x // S.IsWord β x} := finite_setOf_isOperatorWord β
  Quotient.finite _

/-- A word chosen in every class, for the classes of all degrees. -/
def classRep (n : Σ β, S.ClassIndex A β) : V := (Quotient.out n.2).val

variable {S A}

/-- The chosen words are words. -/
@[simp]
theorem isWord_classRep (n : Σ β, S.ClassIndex A β) : S.IsWord n.1 (S.classRep A n) :=
  (Quotient.out n.2).property

/-- Two chosen words of the same degree that are congruent modulo the maximal ideal are the same. -/
theorem eq_of_classRep_sub_mem {β : I →₀ ℕ} {b c : S.ClassIndex A β}
    (h : S.classRep A ⟨β, b⟩ - S.classRep A ⟨β, c⟩ ∈ maximalIdeal A • S.lattice A β) : b = c := by
  rw [← Quotient.out_eq b, ← Quotient.out_eq c]
  exact Quotient.sound h

/-- Every vector of a class is congruent to a chosen word of the same degree. -/
theorem exists_sub_classRep_mem {β : I →₀ ℕ} {x : V} (hx : x ∈ S.classes A β) :
    ∃ b : S.ClassIndex A β, x - S.classRep A ⟨β, b⟩ ∈ maximalIdeal A • S.lattice A β := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 hx
  let b : S.ClassIndex A β := Quotient.mk (S.wordSetoid A β) ⟨w, hw⟩
  have h1 : w - S.classRep A ⟨β, b⟩ ∈ maximalIdeal A • S.lattice A β :=
    Quotient.exact (s := S.wordSetoid A β) (Quotient.out_eq b).symm
  exact ⟨b, by simpa using add_mem h h1⟩

/-- The chosen words of degree `β` span the lattice of degree `β`. -/
theorem span_range_classRep_mk (β : I →₀ ℕ) :
    Submodule.span A (Set.range fun b : S.ClassIndex A β => S.classRep A ⟨β, b⟩) =
      S.lattice A β := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact (isWord_classRep ⟨β, b⟩).mem_contentWordLattice
  · refine Submodule.le_of_le_smul_of_le_jacobson (fg_contentWordLattice β)
      (ringJacobson_eq_maximalIdeal A).ge (contentWordLattice_le_iff.2 fun w hw => ?_)
    obtain ⟨b, hb⟩ := exists_sub_classRep_mem (hw.mem_contentWordClasses (A := A))
    have h1 : S.classRep A ⟨β, b⟩ ∈
        Submodule.span A (Set.range fun b : S.ClassIndex A β => S.classRep A ⟨β, b⟩) :=
      Submodule.subset_span ⟨b, rfl⟩
    simpa using add_mem (Submodule.mem_sup_right hb) (Submodule.mem_sup_left h1)

/-- The chosen words of all degrees span the sum of the lattices. -/
theorem span_range_classRep :
    Submodule.span A (Set.range (S.classRep A)) = ⨆ β, S.lattice A β := by
  simp only [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion, span_range_classRep_mk]

/-- The vector `u` is a chosen word. -/
theorem u_mem_range_classRep : S.u ∈ Set.range (S.classRep A) :=
  let n : Σ β, S.ClassIndex A β := ⟨0, Quotient.mk (S.wordSetoid A 0) ⟨S.u, .nil⟩⟩
  ⟨n, isOperatorWord_zero.1 (isWord_classRep n)⟩

end Index

/-! ### The crystal basis -/

section ValuationRing

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
  [Algebra A K] [IsFractionRing A K] [Module A V] [IsScalarTower A K V] {β : I →₀ ℕ}
  (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

omit hpA in
/-- A nonzero combination of the chosen words of one degree over the field is a nonzero multiple of
one over the valuation ring in which some coefficient is `1`. -/
private theorem exists_sum_smul_classRep_eq [Fintype (S.ClassIndex A β)]
    {c : S.ClassIndex A β → K} (hc : c ≠ 0) :
    ∃ (r : K) (w : S.ClassIndex A β → A) (b : S.ClassIndex A β), r ≠ 0 ∧ w b = 1 ∧
      ∑ d, c d • S.classRep A ⟨β, d⟩ = r • ∑ d, w d • S.classRep A ⟨β, d⟩ := by
  obtain ⟨b, hb, h⟩ := ValuationRing.exists_ne_zero_forall_isInteger_div (R := A) hc
  choose w hw using h
  refine ⟨c b, w, b, hb, IsFractionRing.injective A K ?_, ?_⟩
  · rw [hw, div_self hb, map_one]
  · rw [Finset.smul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [← algebraMap_smul K (w d), hw, smul_smul, mul_div_cancel₀ _ hb]

/-- **No nonzero combination of words of one content `β ≠ 0` is killed by every `Eᵢ`.** Let `A` be a
valuation ring with fraction field `K` that acts on `V` through `K`, and let every parameter be the
image of an element of its maximal ideal. Then a `K`-combination of words of content `β ≠ 0` that
every `Eᵢ` kills is zero. -/
theorem eq_zero_of_forall_E_eq_zero (hβ : β ≠ 0) {x : V}
    (hx : x ∈ Submodule.span K {y | S.IsWord β y}) (h : ∀ i, S.E i x = 0) : x = 0 := by
  have := Fintype.ofFinite (S.ClassIndex A β)
  rcases eq_or_ne S.u 0 with hu | hu
  · rw [← Submodule.span_span_of_tower A, ← contentWordLattice_def, hu,
      contentWordLattice_zero_vector] at hx
    simpa using hx
  rw [← Submodule.span_span_of_tower A, ← contentWordLattice_def, ← lattice,
    ← span_range_classRep_mk, Submodule.span_span_of_tower] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨r, w, b, hr, hw, hcw⟩ := exists_sum_smul_classRep_eq hc
  have hcl (d : S.ClassIndex A β) := (isWord_classRep ⟨β, d⟩).mem_contentWordClasses (A := A)
  -- some `Eᵢ` does not kill the class with coefficient `1`
  obtain ⟨i, γ, hγ, hE⟩ : ∃ i γ, β = γ + single i 1 ∧
      S.E i (S.classRep A ⟨β, b⟩) ∉ maximalIdeal A • S.lattice A γ := by
    by_contra! h1
    exact hβ (eq_zero_of_forall_E_mem hpA hu (hcl b) h1)
  subst hγ
  have h1 : S.E i (∑ d, w d • S.classRep A ⟨_, d⟩) = 0 := by
    have h2 := h i
    rw [hcw, map_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left hr
  have h2 := coeff_mem_of_E_sum_mem hpA univ (fun d => S.classRep A ⟨_, d⟩) w
    (fun d _ => hcl d) (fun _ _ _ _ => eq_of_classRep_sub_mem) (h1 ▸ zero_mem _) (mem_univ b) hE
  exact ((maximalIdeal A).one_notMem (hw ▸ h2)).elim

omit [IsDomain A] [ValuationRing A] [IsFractionRing A K] hpA in
/-- `Eᵢ` maps the `K`-span of the words of content `β + αᵢ` into that of the words of content
`β`. -/
private theorem E_mem_span_isWord [IsLocalRing A]
    (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) (i : I) {x : V}
    (hx : x ∈ Submodule.span K {y | S.IsWord (β + single i 1) y}) :
    S.E i x ∈ Submodule.span K {y | S.IsWord β y} := by
  refine (Submodule.span_le (p := (Submodule.span K {y | S.IsWord β y}).comap (S.E i))).2 ?_ hx
  intro y hy
  have h := E_mem_lattice hpA i (hy.mem_contentWordLattice (A := A))
  rw [lattice, contentWordLattice_def] at h
  exact Submodule.span_le_restrictScalars A K _ h

variable (S) in
/-- **The words of different content are independent.** Let `A` be a valuation ring with fraction
field `K` that acts on `V` through `K`, and let every parameter be the image of an element of its
maximal ideal. Then the `K`-spans of the words of content `β`, for all `β`, are independent. -/
theorem iSupIndep_span_isWord : iSupIndep fun β => Submodule.span K {x | S.IsWord β x} := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  suffices h : ∀ (n : ℕ) (t : Finset (I →₀ ℕ)) (x : (I →₀ ℕ) → V), (∀ β ∈ t, β.degree < n) →
      (∀ β ∈ t, x β ∈ Submodule.span K {y | S.IsWord β y}) → ∑ β ∈ t, x β = 0 →
      ∀ β ∈ t, x β = 0 by
    exact fun t x hx hsum β hβ => h (t.sup Finsupp.degree + 1) t x
      (fun γ hγ => Nat.lt_succ_of_le (le_sup (f := Finsupp.degree) hγ)) hx hsum β hβ
  intro n
  induction n with
  | zero => exact fun t x hn _ _ β hβ => absurd (hn β hβ) (by simp)
  | succ n ih =>
    intro t x hn hx hsum
    have hpiece {β} (hβ : β ∈ t) : x β ∈ S.piece β :=
      have h : {y | S.IsWord β y} ⊆ S.piece β := fun y hy => IsWord.mem_piece hy
      Submodule.span_le.2 h (hx β hβ)
    -- every `Eᵢ` kills every summand
    have hE (i : I) {β : I →₀ ℕ} (hβ : β ∈ t) : S.E i (x β) = 0 := by
      by_cases hi : β i = 0
      · exact E_eq_zero_of_apply_eq_zero hi (hpiece hβ)
      obtain ⟨γ, rfl⟩ : ∃ γ, β = γ + single i 1 := ⟨β - single i 1,
        (Finsupp.sub_add_single_one_cancel hi).symm⟩
      refine ih (t.preimage (fun γ => γ + single i 1) (add_left_injective _).injOn)
        (fun γ => S.E i (x (γ + single i 1))) (fun γ hγ => ?_) (fun γ hγ => ?_) ?_ γ (by simpa)
      · simpa using hn _ (mem_preimage (f := fun γ => γ + single i 1).1 hγ)
      · exact E_mem_span_isWord hpA i
          (hx _ (mem_preimage (f := fun γ => γ + single i 1).1 hγ))
      · rw [sum_preimage (fun γ => γ + single i 1) t _ (fun β => S.E i (x β)) fun β hβ h => ?_,
          ← map_sum, hsum, map_zero]
        refine E_eq_zero_of_apply_eq_zero (by_contra fun hi => h ?_) (hpiece hβ)
        exact ⟨β - single i 1, Finsupp.sub_add_single_one_cancel hi⟩
    have h0 {β : I →₀ ℕ} (hβ : β ∈ t) (hβ0 : β ≠ 0) : x β = 0 :=
      eq_zero_of_forall_E_eq_zero hpA hβ0 (hx β hβ) fun i => hE i hβ
    intro β hβ
    rcases eq_or_ne β 0 with rfl | hβ0
    · rwa [sum_eq_single_of_mem 0 hβ fun γ hγ h => h0 hγ h] at hsum
    · exact h0 hβ hβ0

variable (hu : S.u ≠ 0)
include hu

/-- The chosen words of one degree are linearly independent over the field. -/
private theorem linearIndependent_classRep_mk (β : I →₀ ℕ) :
    LinearIndependent K fun b : S.ClassIndex A β => S.classRep A ⟨β, b⟩ := by
  have := Fintype.ofFinite (S.ClassIndex A β)
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra! h
  obtain ⟨r, w, b, hr, hw, hcw⟩ := exists_sum_smul_classRep_eq (Function.ne_iff.2 h)
  rw [hsum] at hcw
  have h1 := coeff_mem_of_sum_mem hpA hu univ (fun d => S.classRep A ⟨β, d⟩) w
    (fun d _ => (isWord_classRep ⟨β, d⟩).mem_contentWordClasses)
    (fun _ _ _ _ => eq_of_classRep_sub_mem)
    ((smul_eq_zero.1 hcw.symm).resolve_left hr ▸ zero_mem _) (mem_univ b)
  exact (maximalIdeal A).one_notMem (hw ▸ h1)

/-- **The chosen words are linearly independent.** Let `A` be a valuation ring with fraction field
`K` that acts on `V` through `K`, let every parameter be the image of an element of its maximal
ideal, and let `u ≠ 0`. Then the words chosen in the classes of all degrees are linearly independent
over `K`. -/
theorem linearIndependent_classRep : LinearIndependent K (S.classRep A) := by
  have hle (β : I →₀ ℕ) : Submodule.span K (Set.range fun b : S.ClassIndex A β =>
      S.classRep A ⟨β, b⟩) ≤ Submodule.span K {x | S.IsWord β x} :=
    Submodule.span_mono (by rintro _ ⟨b, rfl⟩; exact isWord_classRep ⟨β, b⟩)
  exact linearIndependent_iUnion_finite (linearIndependent_classRep_mk hpA hu) fun β t _ hβ =>
    ((iSupIndep_span_isWord S hpA).disjoint_biSup hβ).mono (hle β) (iSup₂_mono fun γ _ => hle γ)

/-- The chosen words are linearly independent modulo the maximal ideal, in all degrees together. -/
private theorem coeff_mem_of_linearCombination_mem (a : (Σ β, S.ClassIndex A β) →₀ A)
    (ha : (a.sum fun n r => r • S.classRep A n) ∈ maximalIdeal A • ⨆ β, S.lattice A β)
    (n : Σ β, S.ClassIndex A β) : a n ∈ maximalIdeal A := by
  have hli := (linearIndependent_classRep hpA hu).restrict_scalars' A
  have h := (Module.Basis.span hli).linearIndependent_mk_smul_top (maximalIdeal A)
  simp only [Module.Basis.span_apply] at h
  exact (Submodule.linearIndependent_mk_smul_top_iff _).1 h a
    (by rwa [span_range_classRep]) n

/-- Let `A` be a valuation ring with fraction field `K` that acts on `V` through `K`, let every
parameter be the image of an element of its maximal ideal `𝔪`, and let `u ≠ 0`. Then no chosen word
is zero modulo `𝔪`. -/
theorem classRep_notMem_smul (n : Σ β, S.ClassIndex A β) :
    S.classRep A n ∉ maximalIdeal A • ⨆ β, S.lattice A β := fun h => by
  have h1 := coeff_mem_of_linearCombination_mem hpA hu (single n 1) (by simpa using h) n
  rw [single_eq_same] at h1
  exact (maximalIdeal A).one_notMem h1

/-- Let `A` be a valuation ring with fraction field `K` that acts on `V` through `K`, let every
parameter be the image of an element of its maximal ideal `𝔪`, and let `u ≠ 0`. Then two chosen
words, of any degrees, that are congruent modulo `𝔪` have the same index. -/
theorem eq_of_classRep_sub_mem_iSup {m n : Σ β, S.ClassIndex A β}
    (h : S.classRep A m - S.classRep A n ∈ maximalIdeal A • ⨆ β, S.lattice A β) : m = n := by
  by_contra hmn
  have h1 := coeff_mem_of_linearCombination_mem hpA hu (single m 1 - single n 1)
    (by simpa [Finsupp.sum_sub_index, sub_smul] using h) m
  rw [_root_.sub_apply, single_eq_same, single_eq_of_ne hmn, sub_zero] at h1
  exact (maximalIdeal A).one_notMem h1

/-- **Every class contains exactly one chosen word.** Let `A` be a valuation ring with fraction
field `K` that acts on `V` through `K`, let every parameter be the image of an element of its
maximal ideal `𝔪`, and let `u ≠ 0`. Then a vector congruent to a word modulo `𝔪` is congruent to
exactly one chosen word. -/
theorem existsUnique_sub_classRep_mem {β : I →₀ ℕ} {x : V} (hx : x ∈ S.classes A β) :
    ∃! n, x - S.classRep A n ∈ maximalIdeal A • ⨆ β, S.lattice A β := by
  obtain ⟨b, hb⟩ := exists_sub_classRep_mem hx
  have h := smul_mono_right (maximalIdeal A) (le_iSup (S.lattice A) β) hb
  exact ⟨⟨β, b⟩, h, fun n hn => eq_of_classRep_sub_mem_iSup hpA hu (by
    simpa using sub_mem h hn)⟩

omit hu in
/-- **The vector `u` is the only chosen word killed by every `Eᵢ`.** Let `A` be a valuation ring
with fraction field `K` that acts on `V` through `K`, and let every parameter be the image of an
element of its maximal ideal `𝔪`. Then a chosen word is `u` if and only if every `Eᵢ` maps it to
zero modulo `𝔪`. -/
theorem classRep_eq_u_iff (n : Σ β, S.ClassIndex A β) : S.classRep A n = S.u ↔
    ∀ i, S.E i (S.classRep A n) ∈ maximalIdeal A • ⨆ β, S.lattice A β := by
  have hn := isWord_classRep n
  rcases eq_or_ne S.u 0 with hu | hu
  · have h0 := hn.mem_contentWordLattice (A := A)
    simp only [hu, contentWordLattice_zero_vector, Submodule.mem_bot] at h0
    simp [h0, hu]
  constructor
  · intro h i
    rw [h, E_eq_zero_of_apply_eq_zero (β := 0) rfl S.u_mem_piece]
    exact zero_mem _
  · intro h
    have h0 : n.1 = 0 := by
      refine eq_zero_of_forall_E_mem hpA hu (hn.mem_contentWordClasses (A := A)) fun i γ hγ => ?_
      have hc := hn.mem_contentWordClasses (A := A)
      rw [hγ] at hc
      refine (E_mem_smul_lattice_or hpA i hc).resolve_right fun h1 => ?_
      obtain ⟨m, hm, -⟩ := existsUnique_sub_classRep_mem hpA hu h1.1
      exact classRep_notMem_smul hpA hu m (by simpa using sub_mem (h i) hm)
    rw [h0] at hn
    exact isOperatorWord_zero.1 hn

/-- `Fᵢ` and `Eᵢ` are inverse to each other on the chosen words, modulo the maximal ideal. -/
private theorem F_classRep_sub_mem_iff (i : I) (m n : Σ β, S.ClassIndex A β) :
    S.F i (S.classRep A m) - S.classRep A n ∈ maximalIdeal A • ⨆ β, S.lattice A β ↔
      S.E i (S.classRep A n) - S.classRep A m ∈ maximalIdeal A • ⨆ β, S.lattice A β := by
  have hle (β) := smul_mono_right (maximalIdeal A) (le_iSup (S.lattice A) β)
  have hc (n : Σ β, S.ClassIndex A β) := (isWord_classRep n).mem_contentWordClasses (A := A)
  obtain ⟨β, b⟩ := m
  obtain ⟨γ, c⟩ := n
  constructor <;> intro h
  · obtain ⟨d, hd⟩ := exists_sub_classRep_mem (apply_mem_contentWordClasses i (hc ⟨β, b⟩))
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 <|
      eq_of_classRep_sub_mem_iSup hpA hu (by simpa using sub_mem h (hle _ hd))
    obtain rfl := eq_of_heq h1
    exact hle _ ((E_sub_mem_iff_F_sub_mem hpA (hc ⟨β, b⟩) (hc ⟨_, _⟩)).2 hd)
  · by_cases hγ : γ i = 0
    · rw [E_eq_zero_of_apply_eq_zero hγ (isWord_classRep ⟨γ, c⟩).mem_piece, zero_sub,
        neg_mem_iff] at h
      exact absurd h (classRep_notMem_smul hpA hu _)
    obtain ⟨δ, rfl⟩ : ∃ δ, γ = δ + single i 1 := ⟨γ - single i 1,
      (Finsupp.sub_add_single_one_cancel hγ).symm⟩
    rcases E_mem_smul_lattice_or hpA i (hc ⟨_, c⟩) with h1 | ⟨h1, -⟩
    · exact absurd (by simpa using sub_mem (hle _ h1) h) (classRep_notMem_smul hpA hu ⟨β, b⟩)
    · obtain ⟨d, hd⟩ := exists_sub_classRep_mem h1
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 <|
        eq_of_classRep_sub_mem_iSup hpA hu (by simpa using sub_mem h (hle _ hd))
      obtain rfl := eq_of_heq h2
      exact hle _ ((E_sub_mem_iff_F_sub_mem hpA (hc ⟨_, d⟩) (hc ⟨_, c⟩)).1 hd)

/-- **The crystal basis of a two-sided boson system.** Let `A` be a valuation ring with fraction
field `K` that acts on `V` through `K`, let every parameter be the image of an element of its
maximal ideal, let `u ≠ 0`, and let `V` be spanned over `K` by the words `F_(i₁) ⋯ F_(iₙ) u`. Then
the sum of the lattices of all degrees, with the chosen words, is a crystal basis for the operators
`Fᵢ` and `Eᵢ`. -/
theorem isCrystalBasis
    (hspan : Submodule.span K (Set.range fun w : List I => (w.map S.F).prod S.u) = ⊤) :
    IsCrystalBasis S.F S.E S.piece (⨆ β, S.lattice A β) (Set.range (S.classRep A)) := by
  have hle (β) := smul_mono_right (maximalIdeal A) (le_iSup (S.lattice A) β)
  have hc (n : Σ β, S.ClassIndex A β) := (isWord_classRep n).mem_contentWordClasses (A := A)
  have htop : ⊤ ≤ Submodule.span K (Set.range (S.classRep A)) := by
    rw [← hspan, ← Submodule.span_span_of_tower A, ← wordLattice_def, ← iSup_contentWordLattice,
      ← span_range_classRep, Submodule.span_span_of_tower]
  let b := Module.Basis.mk (linearIndependent_classRep hpA hu) htop
  have hb : ⇑b = S.classRep A := Module.Basis.coe_mk ..
  rw [← span_range_classRep, ← hb]
  refine b.isCrystalBasis (fun n => ⟨n.1, ?_⟩) (fun i n => .inr ?_) (fun i n => ?_) ?_ <;>
    simp only [hb, span_range_classRep]
  · exact (isWord_classRep n).mem_piece
  · obtain ⟨d, hd⟩ := exists_sub_classRep_mem (apply_mem_contentWordClasses i (hc n))
    exact ⟨⟨_, d⟩, hle _ hd⟩
  · obtain ⟨γ, c⟩ := n
    by_cases hγ : γ i = 0
    · rw [E_eq_zero_of_apply_eq_zero hγ (isWord_classRep ⟨γ, c⟩).mem_piece]
      exact .inl (zero_mem _)
    obtain ⟨δ, rfl⟩ : ∃ δ, γ = δ + single i 1 := ⟨γ - single i 1,
      (Finsupp.sub_add_single_one_cancel hγ).symm⟩
    refine (E_mem_smul_lattice_or hpA i (hc ⟨_, c⟩)).imp (fun h => hle _ h) fun h => ?_
    obtain ⟨d, hd⟩ := exists_sub_classRep_mem h.1
    exact ⟨⟨δ, d⟩, hle _ hd⟩
  · exact F_classRep_sub_mem_iff hpA hu

end ValuationRing

end BosonSystem

end TauCeti
