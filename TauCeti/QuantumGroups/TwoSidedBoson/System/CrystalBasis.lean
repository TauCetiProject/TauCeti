/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.QuantumGroups.TwoSidedBoson.System.Classes
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic

import TauCeti.LinearAlgebra.LinearIndependent.Quotient.SMul
import TauCeti.RingTheory.Valuation.NormalizedCombination

/-!
# The crystal basis of a two-sided boson system

Let `S` be a `TauCeti.BosonSystem` over a field `K` with `u ≠ 0`, whose vector space `V` is spanned
over `K` by the words `F_(i₁) ⋯ F_(iₙ) u`. Let `A` be a valuation ring with fraction field `K` that
acts on `V` through `K`, such that every parameter of `S` is the image of an element of its maximal
ideal `𝔪`. Choose one word in every class of words modulo `𝔪`. This file proves that the sum of the
lattices `L_β`, which is `TauCeti.wordLattice`, and the chosen words form a crystal basis.

That the homogeneous parts are independent is part of the structure `BosonSystem`, and so the words
of different content are independent. What is proved here is the independence over `K` of the chosen
words of one degree, without a bilinear form. They are linearly independent modulo `𝔪` by
`TauCeti.BosonSystem.coeff_mem_of_sum_mem`. In a linear relation over `K` one coefficient divides
all others over `A`, and after division by it the relation contradicts the independence modulo `𝔪`.
The same argument shows that a combination of words of content `β ≠ 0` is zero if every `Eᵢ` kills
it.

## Main definitions

* `TauCeti.BosonSystem.ClassIndex`: the classes of the words of content `β` modulo `𝔪`.
* `TauCeti.BosonSystem.classRep`: the family of the chosen words, indexed by the classes of all
  degrees. These are the cases of `TauCeti.ContentWordClassIndex` and `TauCeti.contentWordClassRep`
  for the operators `Fᵢ` and the vector `u`.

## Main results

The first result holds for every `BosonSystem`. The others are for a valuation ring `A` and
parameters as above. That `u ≠ 0` is assumed in `linearIndependent_classRep`, `isCrystalBasis` and
`existsUnique_sub_classRep_mem`, and that the words span `V` over `K` only in `isCrystalBasis`.

* `TauCeti.BosonSystem.iSupIndep_span_isWord`: the spans of the words of different content are
  independent.
* `TauCeti.BosonSystem.eq_zero_of_forall_E_eq_zero`: a `K`-combination of words of content `β ≠ 0`
  that every `Eᵢ` kills is zero.
* `TauCeti.BosonSystem.linearIndependent_classRep`: the chosen words are linearly independent over
  `K`.
* `TauCeti.BosonSystem.isCrystalBasis`: they form a crystal basis of the sum of the lattices.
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

/-- The classes of the words of content `β` modulo the maximal ideal of the local ring `A`. -/
abbrev ClassIndex (β : I →₀ ℕ) : Type _ := ContentWordClassIndex A S.F S.u β

/-- A word chosen in every class, for the classes of all degrees. -/
abbrev classRep : (Σ β, S.ClassIndex A β) → V := contentWordClassRep A S.F S.u

end Index

/-- **The words of different content are independent**: the `K`-spans of the words of content `β`,
for all `β`, are independent, because the homogeneous parts of a `BosonSystem` are. -/
theorem iSupIndep_span_isWord (S : BosonSystem I K V) :
    iSupIndep fun β => Submodule.span K {x | S.IsWord β x} :=
  S.iSupIndep_piece.mono fun _ => Submodule.span_le.2 fun _ h => IsWord.mem_piece h

/-! ### The crystal basis -/

section ValuationRing

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
  [Algebra A K] [IsFractionRing A K] [Module A V] [IsScalarTower A K V] {β : I →₀ ℕ}
  (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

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
  have hx' : x ∈ Submodule.span K
      (Set.range fun d : S.ClassIndex A β => S.classRep A ⟨β, d⟩) := by
    rwa [← Submodule.span_span_of_tower A, span_range_contentWordClassRep_mk,
      contentWordLattice_def, Submodule.span_span_of_tower]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx'
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨w, b, hb, hw, hcw⟩ := ValuationRing.exists_eq_one_and_sum_smul_eq_smul (R := A) hc
    fun d => S.classRep A ⟨β, d⟩
  have hcl (d : S.ClassIndex A β) : S.classRep A ⟨β, d⟩ ∈ S.classes A β :=
    contentWordClassRep_mem_contentWordClasses ⟨β, d⟩
  -- some `Eᵢ` does not kill the class with coefficient `1`
  obtain ⟨i, γ, hγ, hE⟩ : ∃ i γ, β = γ + single i 1 ∧
      S.E i (S.classRep A ⟨β, b⟩) ∉ maximalIdeal A • S.lattice A γ := by
    by_contra! h1
    exact hβ (eq_zero_of_forall_E_mem hpA hu (hcl b) h1)
  subst hγ
  have h1 : S.E i (∑ d, w d • S.classRep A ⟨_, d⟩) = 0 := by
    have h2 := h i
    rw [hcw, map_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left hb
  have h2 := coeff_mem_of_E_sum_mem hpA univ (fun d => S.classRep A ⟨_, d⟩) w
    (fun d _ => hcl d) (fun _ _ _ _ => eq_of_contentWordClassRep_sub_mem) (h1 ▸ zero_mem _)
    (mem_univ b) hE
  exact ((maximalIdeal A).one_notMem (hw ▸ h2)).elim

variable (hu : S.u ≠ 0)
include hu

/-- The chosen words of one degree are linearly independent over the field. -/
private theorem linearIndependent_classRep_mk (β : I →₀ ℕ) :
    LinearIndependent K fun b : S.ClassIndex A β => S.classRep A ⟨β, b⟩ := by
  have := Fintype.ofFinite (S.ClassIndex A β)
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra! h
  obtain ⟨w, b, hb, hw, hcw⟩ := ValuationRing.exists_eq_one_and_sum_smul_eq_smul (R := A)
    (Function.ne_iff.2 h) fun d => S.classRep A ⟨β, d⟩
  rw [hsum] at hcw
  have h1 := coeff_mem_of_sum_mem hpA hu univ (fun d => S.classRep A ⟨β, d⟩) w
    (fun d _ => contentWordClassRep_mem_contentWordClasses ⟨β, d⟩)
    (fun _ _ _ _ => eq_of_contentWordClassRep_sub_mem)
    ((smul_eq_zero.1 hcw.symm).resolve_left hb ▸ zero_mem _) (mem_univ b)
  exact (maximalIdeal A).one_notMem (hw ▸ h1)

/-- **The chosen words are linearly independent.** Let `A` be a valuation ring with fraction field
`K` that acts on `V` through `K`, let every parameter be the image of an element of its maximal
ideal, and let `u ≠ 0`. Then the words chosen in the classes of all degrees are linearly independent
over `K`. -/
theorem linearIndependent_classRep : LinearIndependent K (S.classRep A) := by
  have hle (β : I →₀ ℕ) : Submodule.span K (Set.range fun b : S.ClassIndex A β =>
      S.classRep A ⟨β, b⟩) ≤ Submodule.span K {x | S.IsWord β x} :=
    Submodule.span_mono (by
      rintro _ ⟨b, rfl⟩
      exact isOperatorWord_contentWordClassRep (A := A) ⟨β, b⟩)
  exact linearIndependent_iUnion_finite (linearIndependent_classRep_mk hpA hu) fun β t _ hβ =>
    ((iSupIndep_span_isWord S).disjoint_biSup hβ).mono (hle β) (iSup₂_mono fun γ _ => hle γ)

/-- The chosen words are linearly independent modulo the maximal ideal, in all degrees together. -/
private theorem coeff_mem_of_linearCombination_mem (a : (Σ β, S.ClassIndex A β) →₀ A)
    (ha : (a.sum fun n r => r • S.classRep A n) ∈ maximalIdeal A • wordLattice A S.F S.u)
    (n : Σ β, S.ClassIndex A β) : a n ∈ maximalIdeal A :=
  (((linearIndependent_classRep hpA hu).restrict_scalars' A
    ).finsuppSum_smul_mem_smul_span_range_iff a).1 (by rwa [span_range_contentWordClassRep]) n

/-- Let `A` be a valuation ring with fraction field `K` that acts on `V` through `K`, let every
parameter be the image of an element of its maximal ideal `𝔪`, and let `u ≠ 0`. Then no chosen word
is zero modulo `𝔪`. -/
theorem classRep_notMem_smul (n : Σ β, S.ClassIndex A β) :
    S.classRep A n ∉ maximalIdeal A • wordLattice A S.F S.u := fun h => by
  have h1 := coeff_mem_of_linearCombination_mem hpA hu (single n 1) (by simpa using h) n
  rw [single_eq_same] at h1
  exact (maximalIdeal A).one_notMem h1

/-- Let `A` be a valuation ring with fraction field `K` that acts on `V` through `K`, let every
parameter be the image of an element of its maximal ideal `𝔪`, and let `u ≠ 0`. Then two chosen
words, of any degrees, that are congruent modulo `𝔪` have the same index. -/
theorem eq_of_classRep_sub_mem_smul_wordLattice {m n : Σ β, S.ClassIndex A β}
    (h : S.classRep A m - S.classRep A n ∈ maximalIdeal A • wordLattice A S.F S.u) : m = n := by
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
    ∃! n, x - S.classRep A n ∈ maximalIdeal A • wordLattice A S.F S.u := by
  obtain ⟨b, hb⟩ := exists_sub_contentWordClassRep_mem hx
  have hle : S.lattice A β ≤ wordLattice A S.F S.u := contentWordLattice_le_wordLattice β
  have h := smul_mono_right (maximalIdeal A) hle hb
  exact ⟨⟨β, b⟩, h, fun n hn => eq_of_classRep_sub_mem_smul_wordLattice hpA hu (by
    simpa using sub_mem h hn)⟩

omit hu in
/-- **The vector `u` is the only chosen word killed by every `Eᵢ`.** Let `A` be a valuation ring
with fraction field `K` that acts on `V` through `K`, and let every parameter be the image of an
element of its maximal ideal `𝔪`. Then a chosen word is `u` if and only if every `Eᵢ` maps it to
zero modulo `𝔪`. -/
theorem classRep_eq_u_iff (n : Σ β, S.ClassIndex A β) : S.classRep A n = S.u ↔
    ∀ i, S.E i (S.classRep A n) ∈ maximalIdeal A • wordLattice A S.F S.u := by
  have hn : S.IsWord n.1 (S.classRep A n) := isOperatorWord_contentWordClassRep n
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

omit [IsFractionRing A K] hu in
/-- Modulo the maximal ideal, `Eᵢ` maps a chosen word to zero or to a chosen word whose degree is
smaller by the unit vector of `i`. -/
private theorem E_classRep_mem_or (i : I) {γ : I →₀ ℕ} (c : S.ClassIndex A γ) :
    S.E i (S.classRep A ⟨γ, c⟩) ∈ maximalIdeal A • wordLattice A S.F S.u ∨
      ∃ (δ : I →₀ ℕ) (d : S.ClassIndex A δ), γ = δ + single i 1 ∧
        S.E i (S.classRep A ⟨γ, c⟩) - S.classRep A ⟨δ, d⟩ ∈ maximalIdeal A • S.lattice A δ := by
  have hw : S.IsWord γ (S.classRep A ⟨γ, c⟩) := isOperatorWord_contentWordClassRep ⟨γ, c⟩
  by_cases hγ : γ i = 0
  · rw [E_eq_zero_of_apply_eq_zero hγ (IsWord.mem_piece hw)]
    exact .inl (zero_mem _)
  obtain ⟨δ, rfl⟩ : ∃ δ, γ = δ + single i 1 := ⟨γ - single i 1,
    (Finsupp.sub_add_single_one_cancel hγ).symm⟩
  have hle : S.lattice A δ ≤ wordLattice A S.F S.u := contentWordLattice_le_wordLattice δ
  refine (E_mem_smul_lattice_or hpA i (hw.mem_contentWordClasses (A := A))).imp
    (fun h => smul_mono_right (maximalIdeal A) hle h) fun h => ?_
  obtain ⟨d, hd⟩ := exists_sub_contentWordClassRep_mem h.1
  exact ⟨δ, d, rfl, hd⟩

/-- `Fᵢ` and `Eᵢ` are inverse to each other on the chosen words, modulo the maximal ideal. -/
private theorem F_classRep_sub_mem_iff (i : I) (m n : Σ β, S.ClassIndex A β) :
    S.F i (S.classRep A m) - S.classRep A n ∈ maximalIdeal A • wordLattice A S.F S.u ↔
      S.E i (S.classRep A n) - S.classRep A m ∈ maximalIdeal A • wordLattice A S.F S.u := by
  have hle (β : I →₀ ℕ) : maximalIdeal A • S.lattice A β ≤ maximalIdeal A • wordLattice A S.F S.u :=
    smul_mono_right _ (contentWordLattice_le_wordLattice β)
  have hc (n : Σ β, S.ClassIndex A β) : S.classRep A n ∈ S.classes A n.1 :=
    contentWordClassRep_mem_contentWordClasses n
  obtain ⟨β, b⟩ := m
  obtain ⟨γ, c⟩ := n
  constructor <;> intro h
  · obtain ⟨d, hd⟩ :=
      exists_sub_contentWordClassRep_mem (apply_mem_contentWordClasses i (hc ⟨β, b⟩))
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 <| eq_of_classRep_sub_mem_smul_wordLattice hpA hu
      (m := ⟨_, d⟩) (n := ⟨γ, c⟩) (by simpa using sub_mem h (hle _ hd))
    obtain rfl := eq_of_heq h1
    exact hle _ ((E_sub_mem_iff_F_sub_mem hpA (hc ⟨β, b⟩) (hc ⟨_, _⟩)).2 hd)
  · rcases E_classRep_mem_or hpA i c with h1 | ⟨δ, d, rfl, hd⟩
    · exact absurd (by simpa using sub_mem h1 h) (classRep_notMem_smul hpA hu ⟨β, b⟩)
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 <| eq_of_classRep_sub_mem_smul_wordLattice hpA hu
        (m := ⟨δ, d⟩) (n := ⟨β, b⟩) (by simpa using sub_mem h (hle _ hd))
      obtain rfl := eq_of_heq h2
      exact hle _ ((E_sub_mem_iff_F_sub_mem hpA (hc ⟨_, d⟩) (hc ⟨_, c⟩)).1 hd)

/-- **The crystal basis of a two-sided boson system.** Let `A` be a valuation ring with fraction
field `K` that acts on `V` through `K`, let every parameter be the image of an element of its
maximal ideal, let `u ≠ 0`, and let `V` be spanned over `K` by the words `F_(i₁) ⋯ F_(iₙ) u`. Then
the sum of the lattices of all degrees, with the chosen words, is a crystal basis for the operators
`Fᵢ` and `Eᵢ`. -/
theorem isCrystalBasis
    (hspan : Submodule.span K (Set.range fun w : List I => (w.map S.F).prod S.u) = ⊤) :
    IsCrystalBasis S.F S.E S.piece (wordLattice A S.F S.u) (Set.range (S.classRep A)) := by
  have hle (β : I →₀ ℕ) : maximalIdeal A • S.lattice A β ≤ maximalIdeal A • wordLattice A S.F S.u :=
    smul_mono_right _ (contentWordLattice_le_wordLattice β)
  have hc (n : Σ β, S.ClassIndex A β) : S.classRep A n ∈ S.classes A n.1 :=
    contentWordClassRep_mem_contentWordClasses n
  have htop : ⊤ ≤ Submodule.span K (Set.range (S.classRep A)) := by
    rw [← hspan, ← Submodule.span_span_of_tower A, ← wordLattice_def,
      ← span_range_contentWordClassRep, Submodule.span_span_of_tower]
  let b := Module.Basis.mk (linearIndependent_classRep hpA hu) htop
  have hb : ⇑b = S.classRep A := Module.Basis.coe_mk ..
  have hL : Submodule.span A (Set.range (S.classRep A)) = wordLattice A S.F S.u :=
    span_range_contentWordClassRep
  rw [← hL, ← hb]
  refine b.isCrystalBasis (fun n => ⟨n.1, ?_⟩) (fun i n => .inr ?_) (fun i n => ?_) ?_ <;>
    simp only [hb, hL]
  · exact IsWord.mem_piece (isOperatorWord_contentWordClassRep n)
  · obtain ⟨d, hd⟩ := exists_sub_contentWordClassRep_mem (apply_mem_contentWordClasses i (hc n))
    exact ⟨⟨_, d⟩, hle _ hd⟩
  · obtain ⟨γ, c⟩ := n
    exact (E_classRep_mem_or hpA i c).imp_right fun ⟨δ, d, _, hd⟩ => ⟨⟨δ, d⟩, hle _ hd⟩
  · exact F_classRep_sub_mem_iff hpA hu

end ValuationRing

end BosonSystem

end TauCeti
