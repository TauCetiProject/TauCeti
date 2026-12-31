/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.System.Classes
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic

import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Data.Finsupp.Single
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# The crystal basis of a two-sided boson system

Let `S` be a `TauCeti.BosonSystem` over a field `K` with `u ≠ 0`, whose vector space `V` is spanned
over `K` by the words `F_(i₁) ⋯ F_(iₙ) u`. Let `A` be a local ring with fraction field `K` that acts
on `V` through `K`, such that every parameter of `S` is the image of an element of its maximal ideal
`𝔪`. Choose one word in every class of words modulo `𝔪`. This file proves that the sum of the
lattices `L_β`, which is `TauCeti.wordLattice`, and the chosen words `TauCeti.BosonSystem.classRep`
form a crystal basis.

The words of different content are independent by `TauCeti.BosonSystem.iSupIndep_span_isWord`. What
is proved here is the independence over `K` of the chosen words of one degree, without a bilinear
form. First let `A` be a valuation ring with fraction field `K`. In a linear relation over `K` one
coefficient divides all others over `A`. After division by it, some `Eᵢ` does not kill the class
with coefficient `1`, which contradicts the independence of the classes modulo `𝔪`
(`TauCeti.BosonSystem.coeff_mem_of_E_sum_mem`). The same argument shows that a combination of words
of content `β ≠ 0` is zero if every `Eᵢ` kills it. For any local ring `A`, the image of `A` in `K`
is dominated by a valuation ring `B` of `K`, and words in different classes for `A` are in
different classes for `B`, by induction on the degree.

## Main results

The results are for a commutative local ring `A` with an algebra structure on `K`, and parameters as
above. That `u ≠ 0` and that `A` acts on `V` through `K` is assumed in `linearIndependent_classRep`
and `isCrystalBasis`. That `K` is the fraction field of `A` and that the words span `V` over `K` is
assumed only in `isCrystalBasis`.

* `TauCeti.BosonSystem.eq_zero_of_forall_E_eq_zero`: a `K`-combination of words of content `β ≠ 0`
  that every `Eᵢ` kills is zero.
* `TauCeti.BosonSystem.linearIndependent_classRep`: the chosen words are linearly independent over
  `K`.
* `TauCeti.BosonSystem.isCrystalBasis`: they form a crystal basis of the sum of the lattices.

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

/-! ### The operators on the chosen words -/

section LocalRing

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]
  (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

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
    (fun h => Submodule.smul_mono le_rfl hle h) fun h => ?_
  obtain ⟨d, hd⟩ := exists_sub_contentWordClassRep_mem h.1
  exact ⟨δ, d, rfl, hd⟩

/-- `Fᵢ` and `Eᵢ` are inverse to each other on the chosen words, modulo the maximal ideal. -/
private theorem F_classRep_sub_mem_iff (hu : S.u ≠ 0) (i : I) (m n : Σ β, S.ClassIndex A β) :
    S.F i (S.classRep A m) - S.classRep A n ∈ maximalIdeal A • wordLattice A S.F S.u ↔
      S.E i (S.classRep A n) - S.classRep A m ∈ maximalIdeal A • wordLattice A S.F S.u := by
  have hle (β : I →₀ ℕ) : maximalIdeal A • S.lattice A β ≤ maximalIdeal A • wordLattice A S.F S.u :=
    Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β)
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
    · exact absurd (by simpa using sub_mem h1 h)
        (notMem_smul_wordLattice_of_mem_classes hpA hu (hc ⟨β, b⟩))
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 <| eq_of_classRep_sub_mem_smul_wordLattice hpA hu
        (m := ⟨δ, d⟩) (n := ⟨β, b⟩) (by simpa using sub_mem h (hle _ hd))
      obtain rfl := eq_of_heq h2
      exact hle _ ((E_sub_mem_iff_F_sub_mem hpA (hc ⟨_, d⟩) (hc ⟨_, c⟩)).1 hd)

end LocalRing

/-! ### Independence over a valuation ring -/

/-- Let `A` be a valuation ring with fraction field `K`. If every `Eᵢ` kills a `K`-combination of
pairwise incongruent words of degree `β ≠ 0`, then all its coefficients are zero. -/
private theorem eq_zero_of_forall_E_sum_eq_zero_of_valuationRing {S : BosonSystem I K V}
    {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] [Algebra A K] [IsFractionRing A K]
    [Module A V] [IsScalarTower A K V] {β : I →₀ ℕ}
    (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) (hu : S.u ≠ 0)
    (hβ : β ≠ 0) {ι : Type*} [Fintype ι] {b : ι → V} (hb : ∀ d, S.IsWord β (b d))
    (hne : ∀ d e, b d - b e ∈ maximalIdeal A • S.lattice A β → d = e) {c : ι → K}
    (h : ∀ i, S.E i (∑ d, c d • b d) = 0) : c = 0 := by
  by_contra hc
  -- divide by a coefficient that divides all others
  obtain ⟨w, d₀, -, hw, hwc⟩ :=
    ValuationRing.exists_eq_one_and_algebraMap_comp_eq_smul (R := A) hc
  have hsum : ∑ d, w d • b d = (c d₀)⁻¹ • ∑ d, c d • b d := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd : algebraMap A K (w d) = (c d₀)⁻¹ * c d := congrFun hwc d
    rw [← algebraMap_smul K (w d), hd, smul_smul]
  have hcl (d : ι) : b d ∈ S.classes A β := (hb d).mem_contentWordClasses
  -- some `Eᵢ` does not kill the class with coefficient `1`
  obtain ⟨i, γ, hγ, hE⟩ : ∃ i γ, β = γ + single i 1 ∧
      S.E i (b d₀) ∉ maximalIdeal A • S.lattice A γ := by
    by_contra! h1
    exact hβ (eq_zero_of_forall_E_mem hpA hu (hcl d₀) h1)
  subst hγ
  have h1 : S.E i (∑ d, w d • b d) = 0 := by rw [hsum, map_smul, h i, smul_zero]
  have h2 := coeff_mem_of_E_sum_mem hpA univ b w (fun d _ => hcl d) (fun d _ e _ => hne d e)
    (h1 ▸ zero_mem _) (mem_univ d₀) hE
  exact (maximalIdeal A).one_notMem (hw ▸ h2)

/-! ### Comparison of two local rings -/

section Comparison

variable {S : BosonSystem I K V} {A B : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V] [CommRing B] [IsLocalRing B] [Algebra B K] [Module B V]
  [IsScalarTower B K V]

/-- A local homomorphism `A → B` over `K` maps `𝔪` times a lattice for `A` into `𝔪` times that for
`B`. -/
private theorem mem_smul_lattice_of_isLocalHom (f : A →+* B) [IsLocalHom f]
    (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a) {β : I →₀ ℕ} {x : V}
    (hx : x ∈ maximalIdeal A • S.lattice A β) : x ∈ maximalIdeal B • S.lattice B β := by
  have hs (a : A) (y : V) : f a • y = a • y := by
    rw [← algebraMap_smul K (f a) y, hf, algebraMap_smul]
  have hL (y : V) (hy : y ∈ S.lattice A β) : y ∈ S.lattice B β := by
    rw [lattice, contentWordLattice_def] at hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact IsOperatorWord.mem_contentWordLattice hy
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a y _ h => exact hs a y ▸ Submodule.smul_mem _ (f a) h
  refine Submodule.smul_induction_on hx (fun a ha y hy => ?_) fun _ _ => add_mem
  exact hs a y ▸ Submodule.smul_mem_smul (_root_.map_nonunit f a ha) (hL y hy)

/-- Members of the classes for `A` that are congruent for `B` are congruent for `A`, if congruence
for `A` implies congruence for `B` in all lattices. -/
private theorem sub_mem_smul_lattice_of_sub_mem
    (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
    (hpB : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal B)) (hu : S.u ≠ 0)
    (hAB : ∀ (β : I →₀ ℕ) (x : V), x ∈ maximalIdeal A • S.lattice A β →
      x ∈ maximalIdeal B • S.lattice B β) {β : I →₀ ℕ} {x y : V} (hx : x ∈ S.classes A β)
    (hy : y ∈ S.classes A β) (hxy : x - y ∈ maximalIdeal B • S.lattice B β) :
    x - y ∈ maximalIdeal A • S.lattice A β := by
  induction β using WellFoundedLT.induction generalizing x y with
  | _ β ih =>
  rcases eq_or_ne β 0 with rfl | hβ
  · obtain ⟨v, hv, h1⟩ := mem_contentWordClasses.1 hx
    obtain ⟨w, hw, h2⟩ := mem_contentWordClasses.1 hy
    rw [isOperatorWord_zero.1 hv] at h1
    rw [isOperatorWord_zero.1 hw] at h2
    simpa using sub_mem h1 h2
  -- `x ≡ Fᵢ v` for a word `v`, so `Eᵢ x ≡ v`
  obtain ⟨i, γ, v, rfl, hv, h1⟩ := exists_sub_apply_mem_of_mem_contentWordClasses hβ hx
  have hvE : v - S.E i y ∈ maximalIdeal B • S.lattice B γ := by
    have h2 := hAB _ _ (E_sub_mem_of_sub_F_mem hpA i h1)
    have h3 := E_mem_smul_lattice hpB i hxy
    rw [map_sub] at h3
    simpa using sub_mem h3 h2
  rcases E_mem_smul_lattice_or hpA i hy with h2 | ⟨h2, h3⟩
  · exact absurd (by simpa using add_mem hvE (hAB _ _ h2))
      (notMem_smul_lattice_of_mem_classes hpB hu hv.mem_contentWordClasses)
  · have h4 := apply_mem_smul_contentWordLattice i
      (ih γ (lt_add_single γ i one_pos) hv.mem_contentWordClasses h2 hvE)
    rw [map_sub] at h4
    simpa using add_mem h1 (add_mem h4 h3)

end Comparison

/-! ### The crystal basis -/

section Basis

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V] {β : I →₀ ℕ}
  (hpA : ∀ i, S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hpA

/-- If every `Eᵢ` kills a `K`-combination of pairwise incongruent words of degree `β ≠ 0`, then all
its coefficients are zero. -/
private theorem eq_zero_of_forall_E_sum_eq_zero (hu : S.u ≠ 0) (hβ : β ≠ 0) {ι : Type*} [Fintype ι]
    {b : ι → V} (hb : ∀ d, S.IsWord β (b d))
    (hne : ∀ d e, b d - b e ∈ maximalIdeal A • S.lattice A β → d = e) {c : ι → K}
    (h : ∀ i, S.E i (∑ d, c d • b d) = 0) : c = 0 := by
  -- a valuation ring `B` of `K` that dominates the image of `A`
  obtain ⟨B, hB, hloc⟩ := _root_.IsLocalRing.exists_factor_valuationRing (algebraMap A K)
  let f : A →+* B := (algebraMap A K).codRestrict B.toSubring hB
  have : IsLocalHom f := hloc
  have hf (a : A) : algebraMap B K (f a) = algebraMap A K a := rfl
  let : Module B V := Module.compHom V (algebraMap B K)
  have : IsScalarTower B K V := .of_algebraMap_smul fun _ _ => rfl
  have hpB (i : I) : S.param i ∈ IsLocalization.coeSubmodule K (maximalIdeal B) := by
    obtain ⟨a, ha, hp⟩ := (IsLocalization.mem_coeSubmodule K _).1 (hpA i)
    exact (IsLocalization.mem_coeSubmodule K _).2
      ⟨f a, _root_.map_nonunit f a ha, (hf a).trans hp⟩
  exact eq_zero_of_forall_E_sum_eq_zero_of_valuationRing hpB hu hβ hb
    (fun d e hde => hne d e (sub_mem_smul_lattice_of_sub_mem hpA hpB hu
      (fun _ _ => mem_smul_lattice_of_isLocalHom f hf) (hb d).mem_contentWordClasses
      (hb e).mem_contentWordClasses hde)) h

omit [Module A V] [IsScalarTower A K V] in
/-- **No nonzero combination of words of one content `β ≠ 0` is killed by every `Eᵢ`.** Let every
parameter be the image of an element of the maximal ideal of a commutative local ring `A` with an
algebra structure on `K`. Then a `K`-combination of words of content `β ≠ 0` that every `Eᵢ` kills
is zero. -/
theorem eq_zero_of_forall_E_eq_zero (hβ : β ≠ 0) {x : V}
    (hx : x ∈ Submodule.span K {y | S.IsWord β y}) (h : ∀ i, S.E i x = 0) : x = 0 := by
  let : Module A V := Module.compHom V (algebraMap A K)
  have : IsScalarTower A K V := .of_algebraMap_smul fun _ _ => rfl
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
  obtain rfl := eq_zero_of_forall_E_sum_eq_zero hpA hu hβ
    (fun d => isOperatorWord_contentWordClassRep ⟨β, d⟩)
    (fun _ _ => eq_of_contentWordClassRep_sub_mem) h
  simp

variable (hu : S.u ≠ 0)
include hu

/-- The chosen words of one degree are linearly independent over the field. -/
private theorem linearIndependent_classRep_mk (β : I →₀ ℕ) :
    LinearIndependent K fun b : S.ClassIndex A β => S.classRep A ⟨β, b⟩ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · -- the only word of degree zero is `u`
    have h0 (b : S.ClassIndex A 0) : S.classRep A ⟨0, b⟩ = S.u :=
      isOperatorWord_zero.1 (isOperatorWord_contentWordClassRep ⟨0, b⟩)
    have : Subsingleton (S.ClassIndex A 0) := ⟨fun b c => by
      have h1 : S.classRep A ⟨0, b⟩ - S.classRep A ⟨0, c⟩ ∈ maximalIdeal A • S.lattice A 0 := by
        rw [h0 b, h0 c, sub_self]
        exact zero_mem _
      exact eq_of_contentWordClassRep_sub_mem h1⟩
    exact (linearIndependent_subsingleton_index_iff _).2 fun b => (h0 b).trans_ne hu
  · have := Fintype.ofFinite (S.ClassIndex A β)
    refine Fintype.linearIndependent_iff.2 fun c hc d => ?_
    have hc0 : c = 0 := eq_zero_of_forall_E_sum_eq_zero hpA hu hβ
      (fun d => isOperatorWord_contentWordClassRep ⟨β, d⟩)
      (fun _ _ => eq_of_contentWordClassRep_sub_mem) fun i => by
        rw [show ∑ d, c d • S.classRep A ⟨β, d⟩ = 0 from hc, map_zero]
    rw [hc0, Pi.zero_apply]

/-- **The chosen words are linearly independent.** Let `A` be a commutative local ring that
acts on `V` through an algebra structure on `K`, let every parameter be the image of an element of
its maximal ideal, and let `u ≠ 0`. Then the words chosen in the classes of all degrees are linearly
independent over `K`. -/
theorem linearIndependent_classRep : LinearIndependent K (S.classRep A) := by
  have hle (β : I →₀ ℕ) : Submodule.span K (Set.range fun b : S.ClassIndex A β =>
      S.classRep A ⟨β, b⟩) ≤ Submodule.span K {x | S.IsWord β x} :=
    Submodule.span_mono (by
      rintro _ ⟨b, rfl⟩
      exact isOperatorWord_contentWordClassRep (A := A) ⟨β, b⟩)
  exact linearIndependent_iUnion_finite (linearIndependent_classRep_mk hpA hu) fun β t _ hβ =>
    ((iSupIndep_span_isWord S).disjoint_biSup hβ).mono (hle β) (iSup₂_mono fun γ _ => hle γ)

/-- **The crystal basis of a two-sided boson system.** Let `A` be a local ring with fraction
field `K` that acts on `V` through `K`, let every parameter be the image of an element of its
maximal ideal, let `u ≠ 0`, and let `V` be spanned over `K` by the words `F_(i₁) ⋯ F_(iₙ) u`. Then
the sum of the lattices of all degrees, with the chosen words, is a crystal basis for the operators
`Fᵢ` and `Eᵢ`. -/
theorem isCrystalBasis [IsFractionRing A K]
    (hspan : Submodule.span K (Set.range fun w : List I => (w.map S.F).prod S.u) = ⊤) :
    IsCrystalBasis S.F S.E S.piece (wordLattice A S.F S.u) (Set.range (S.classRep A)) := by
  have hle (β : I →₀ ℕ) : maximalIdeal A • S.lattice A β ≤ maximalIdeal A • wordLattice A S.F S.u :=
    Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β)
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

end Basis

end BosonSystem

end TauCeti
