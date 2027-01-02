/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SetFamily.ColorabilityDefect
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.Compactness
import TauCeti.Combinatorics.Tucker.Octahedral

/-!
# Dol'nikov's theorem

Let `𝓕` be a family of nonempty finite subsets of `α`. Its *2-colourability defect*
`Set.twoColorabilityDefect` is the least number of points of `α` whose removal leaves a family that
can be 2-coloured: there is a map `c : α → Bool` under which no member of `𝓕` avoiding the removed
points is monochromatic. Dol'nikov's theorem bounds this defect by the chromatic number of the
Kneser graph `TauCeti.kneserGraphOf 𝓕`: if that graph is `r`-colourable, then removing at most
`r` points suffices. Applied to the `k`-subsets of a finite set `α`, it gives Lovász's lower bound
`|α| + 2 - 2k` for the chromatic number of the Kneser graph `KG(α, k)`, in
`TauCeti.card_add_two_le_of_colorable_kneserGraph`.

For finite `α` the proof is Ziegler's reduction to the octahedral Tucker lemma
`TauCeti.octahedral_tucker`.
Given an `r`-colouring of the Kneser graph for which the conclusion fails, label each nonzero
sign vector `σ : α → SignType` (a pair of disjoint sets `σ⁺`, `σ⁻`) as follows. If `σ` has at
least `|α| - r` nonzero coordinates, removing its zero set leaves a member `S` of `𝓕` inside
`σ⁺` or inside `σ⁻`; the label is the colour of `S` plus one, with the sign of `σ` on `S`.
Otherwise the label is `r` plus the number of nonzero coordinates of `σ`, with the sign of `σ` at
one of them. The choices of `S` and of the coordinate depend on `σ` only up to sign, so the
labelling is antipodal, and its values lie strictly between `-|α|` and `|α|`. Tucker's lemma then
gives `A ≠ 0` specializing `B` with opposite labels; comparing the sizes of the labels shows that
both come from members `S ⊆ A⁺ ⊆ B⁺` and `T ⊆ B⁻` (or the same with the signs exchanged) of the
same colour, two adjacent vertices of the Kneser graph with the same colour.

Ziegler chooses `S` as the least candidate in a fixed linear order and the sign of the second
kind of label by comparing `σ⁺` and `σ⁻` in that order. Any choice that is invariant under
negation does the same work; this file chooses arbitrarily among the candidates, and takes the
sign at an arbitrarily chosen point of the support.

An infinite ground set is reduced to its finite subsets by compactness, in the form of Rado's
selection lemma `Finset.rado_selection`: the removed sets have at most `r` points each, so a limit
of them does too.

## Main results

* `TauCeti.dolnikov`: if `kneserGraphOf 𝓕` is `r`-colourable, then some set `Y` of at most `r`
  points and some `c : α → Bool` leave no member of `𝓕` that avoids `Y` monochromatic.
* `TauCeti.twoColorabilityDefect_le_chromaticNumber`: the 2-colourability defect of `𝓕` is at most
  the chromatic number of `kneserGraphOf 𝓕`.

## References

* V. L. Dol'nikov, *A certain combinatorial inequality*, Siberian Math. J. 29 (1988), 375–379.
* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671–691, arXiv:math/0103146: §2 (the colourability defect, p. 3) and Theorem 4.2
  with its combinatorial proof (p. 5).
-/

open Finset SimpleGraph

namespace TauCeti

variable {α : Type*}

namespace Dolnikov

variable {σ τ : α → SignType} {s S T : Finset α}

/-- The sign of `σ` at a point of `s` chosen once for all, or `0` when `s` is empty. -/
private noncomputable def sgnAt (s : Finset α) (σ : α → SignType) : SignType :=
  if h : s.Nonempty then σ h.choose else 0

private lemma sgnAt_neg : sgnAt s (-σ) = -sgnAt s σ := by
  unfold sgnAt
  split_ifs <;> simp

variable [Fintype α] {𝓕 : Set (Finset α)}

private lemma sgnAt_ne_zero (hs : s.Nonempty) (hsσ : s ⊆ signSupport σ) : sgnAt s σ ≠ 0 := by
  simp only [sgnAt, hs, ↓reduceDIte]
  exact mem_signSupport.1 (hsσ hs.choose_spec)

/-- The nonempty members of `𝓕` on which `σ` is constant and nonzero, that is the members
contained in `σ⁺` or in `σ⁻`. -/
private def cands (𝓕 : Set (Finset α)) (σ : α → SignType) : Set (Finset α) :=
  {S | S ∈ 𝓕 ∧ S.Nonempty ∧ S ⊆ signSupport σ ∧ ∀ a ∈ S, ∀ b ∈ S, σ a = σ b}

private lemma cands_neg : cands 𝓕 (-σ) = cands 𝓕 σ := by
  ext S
  simp [cands]

private lemma apply_eq_sgnAt (hS : S ∈ cands 𝓕 σ) {a : α} (ha : a ∈ S) : σ a = sgnAt S σ := by
  simp only [sgnAt, show S.Nonempty from ⟨a, ha⟩, ↓reduceDIte]
  exact hS.2.2.2 _ ha _ (Exists.choose_spec _)

/-- A member of `cands 𝓕 σ`, chosen once for all; it depends on `σ` only up to sign. -/
private noncomputable def cand (𝓕 : Set (Finset α)) (σ : α → SignType) : Finset α :=
  Classical.epsilon (· ∈ cands 𝓕 σ)

private lemma cand_mem (h : (cands 𝓕 σ).Nonempty) : cand 𝓕 σ ∈ cands 𝓕 σ :=
  Classical.epsilon_spec h

/-- Ziegler's labelling of the sign vectors on `α`, for a colouring `col` of the members of `𝓕`
by `r` colours. A sign vector with at least `|α| - r` nonzero coordinates is labelled by the
colour (plus one) of a member of `𝓕` on which it is constant, with that sign; any other is
labelled by `r` plus the size of its support, with the sign at a point of its support. -/
private noncomputable def label (𝓕 : Set (Finset α)) (r : ℕ) (col : Finset α → ℕ)
    (σ : α → SignType) : ℤ :=
  if Fintype.card α ≤ r + #(signSupport σ) then
    sgnAt (cand 𝓕 σ) σ * (col (cand 𝓕 σ) + 1)
  else sgnAt (signSupport σ) σ * (r + #(signSupport σ))

private lemma label_neg {r : ℕ} {col : Finset α → ℕ} : label 𝓕 r col (-σ) = -label 𝓕 r col σ := by
  unfold label
  simp only [cand, signSupport_neg, cands_neg, sgnAt_neg, SignType.coe_neg, neg_mul]
  split_ifs <;> rfl

variable {r : ℕ} {col : Finset α → ℕ}

/-- Labels are nonzero and of absolute value below `|α|`, provided every sign vector with at
least `|α| - r` nonzero coordinates is constant and nonzero on some member of `𝓕`. -/
private lemma label_ne_zero_and_abs_lt (hr : r < Fintype.card α)
    (hcol : ∀ S ∈ 𝓕, col S < r)
    (hcands : ∀ σ : α → SignType, Fintype.card α ≤ r + #(signSupport σ) → (cands 𝓕 σ).Nonempty)
    (hσ : σ ≠ 0) :
    label 𝓕 r col σ ≠ 0 ∧ |label 𝓕 r col σ| < Fintype.card α := by
  have hσ' := signSupport_nonempty.2 hσ
  -- multiplying by a nonzero sign preserves absolute values
  have abs_coe_mul {ε : SignType} (hε : ε ≠ 0) (m : ℤ) : |(ε : ℤ) * m| = |m| := by
    cases ε <;> simp_all
  unfold label
  split_ifs with h
  · have hS := cand_mem (hcands σ h)
    have hε := sgnAt_ne_zero hS.2.1 hS.2.2.1
    have hc := hcol _ hS.1
    rw [← abs_pos, abs_coe_mul hε, abs_of_pos (by omega)]
    constructor <;> omega
  · have hε := sgnAt_ne_zero hσ' subset_rfl
    have hc := hσ'.card_pos
    rw [← abs_pos, abs_coe_mul hε, abs_of_pos (by omega)]
    constructor <;> omega

/-- The heart of Ziegler's argument: if `σ ≠ 0` specializes `τ ≠ σ` and their labels are
opposite, then two disjoint nonempty members of `𝓕` have the same colour. -/
private lemma exists_disjoint_col_eq (hcol : ∀ S ∈ 𝓕, col S < r)
    (hcands : ∀ σ : α → SignType, Fintype.card α ≤ r + #(signSupport σ) → (cands 𝓕 σ).Nonempty)
    (hσ : σ ≠ 0) (hστ : SignSpecializes σ τ) (hne : σ ≠ τ)
    (hlab : label 𝓕 r col σ = -label 𝓕 r col τ) :
    ∃ S ∈ 𝓕, ∃ T ∈ 𝓕, S.Nonempty ∧ Disjoint S T ∧ col S = col T := by
  have hlt : #(signSupport σ) < #(signSupport τ) := card_lt_card <|
    Finset.ssubset_iff_subset_ne.2
      ⟨hστ.signSupport_subset, fun h => hne (hστ.eq_of_signSupport_subset h.ge)⟩
  have hpos := (signSupport_nonempty.2 hσ).card_pos
  have hσ' := sgnAt_ne_zero (signSupport_nonempty.2 hσ) subset_rfl
  have hτ' := sgnAt_ne_zero ((signSupport_nonempty.2 hσ).mono hστ.signSupport_subset) subset_rfl
  -- two labels are opposite only when their sizes agree and their signs are opposite
  have key {ε ε' : SignType} (hε : ε ≠ 0) (hε' : ε' ≠ 0) {m m' : ℤ} (hm : 0 < m) (hm' : 0 < m')
      (h : ε * m = -(ε' * m')) : m = m' ∧ ε' = -ε := by
    cases ε <;> cases ε' <;> simp_all <;> omega
  unfold label at hlab
  by_cases hτ : Fintype.card α ≤ r + #(signSupport τ)
  · have hT := cand_mem (hcands τ hτ)
    have hT0 := sgnAt_ne_zero hT.2.1 hT.2.2.1
    have hcT := hcol _ hT.1
    by_cases hσl : Fintype.card α ≤ r + #(signSupport σ)
    · -- both labels are colours of members of `𝓕`
      simp only [hσl, hτ, ↓reduceIte] at hlab
      set S := cand 𝓕 σ
      set T := cand 𝓕 τ
      have hS := cand_mem (hcands σ hσl)
      have hS0 := sgnAt_ne_zero hS.2.1 hS.2.2.1
      obtain ⟨hc, hε⟩ := key hS0 hT0 (by omega) (by omega) hlab
      refine ⟨S, hS.1, T, hT.1, hS.2.1, disjoint_left.2 fun a haS haT => ?_, by omega⟩
      -- a common point would carry the sign of `σ` on `S` and its opposite
      have h₁ := apply_eq_sgnAt hS haS
      have h₂ := apply_eq_sgnAt hT haT
      rw [hστ.apply_eq (h₁ ▸ hS0), h₁, hε] at h₂
      exact hS0 (SignType.self_eq_neg_iff.1 h₂)
    · -- the label of `σ` is too large to be opposite to that of `τ`
      simp only [hσl, hτ, ↓reduceIte] at hlab
      have := (key hσ' hT0 (by omega) (by omega) hlab).1
      omega
  · -- the support of `σ` is smaller, and so are both labels, which have different sizes
    have hσl : ¬Fintype.card α ≤ r + #(signSupport σ) := by omega
    simp only [hσl, hτ, ↓reduceIte] at hlab
    have := (key hσ' hτ' (by omega) (by omega) hlab).1
    omega

end Dolnikov

end TauCeti

public section

open Finset SimpleGraph

namespace TauCeti

variable {α : Type*}

open Dolnikov in
/-- Dol'nikov's theorem `dolnikov` for a finite ground set. -/
private theorem dolnikov_of_finite [Finite α] {𝓕 : Set (Finset α)}
    (h𝓕 : ∀ S ∈ 𝓕, S.Nonempty) {r : ℕ}
    (hr : (kneserGraphOf 𝓕).Colorable r) :
    ∃ Y : Finset α, #Y ≤ r ∧
      ∃ c : α → Bool, ∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b := by
  classical
  have := Fintype.ofFinite α
  by_contra H
  push Not at H
  -- with `r ≥ |α|`, removing every point would do
  have hrn : r < Fintype.card α := by
    by_contra! h
    obtain ⟨S, hS, hSY, -⟩ := H univ (card_univ (α := α) ▸ h) fun _ => true
    obtain ⟨a, ha⟩ := h𝓕 S hS
    exact disjoint_left.1 hSY ha (mem_univ a)
  obtain ⟨C⟩ := hr
  let col : Finset α → ℕ := fun S => if h : S ∈ 𝓕 then C ⟨S, h⟩ else 0
  have hcol : ∀ S ∈ 𝓕, col S < r := fun S hS => by simp [col, hS]
  -- a sign vector with large support is constant and nonzero on a member of `𝓕`
  have hcands (σ : α → SignType) (hσ : Fintype.card α ≤ r + #(signSupport σ)) :
      (cands 𝓕 σ).Nonempty := by
    obtain ⟨S, hS, hSY, hc⟩ := H (signSupport σ)ᶜ (by rw [card_compl]; omega)
      fun a => decide (σ a = 1)
    have hSσ : S ⊆ signSupport σ := fun a ha => by
      simpa using disjoint_left.1 hSY ha
    refine ⟨S, hS, h𝓕 S hS, hSσ, fun a ha b hb => ?_⟩
    have ha' := mem_signSupport.1 (hSσ ha)
    have hb' := mem_signSupport.1 (hSσ hb)
    have := hc a ha b hb
    revert ha' hb' this
    cases σ a <;> cases σ b <;> simp
  -- transport the labelling to sign vectors on `Fin |α|` and apply Tucker's lemma
  let e := Fintype.equivFin α
  have hnz (X : Fin (Fintype.card α) → SignType) (hX : X ≠ 0) : X ∘ e ≠ 0 := fun h =>
    hX <| funext fun i => by simpa using congrFun h (e.symm i)
  obtain ⟨A, B, hA, hAB, hlab⟩ := octahedral_tucker (hrn.trans_le' (Nat.zero_le r))
    (fun X => label 𝓕 r col (X ∘ e))
    (fun X hX => (label_ne_zero_and_abs_lt hrn hcol hcands (hnz X hX)).2)
    (fun X _ => by rw [Pi.neg_comp, label_neg])
  have hA' := hnz A hA
  have hne : A ∘ e ≠ B ∘ e := by
    rintro h
    rw [h] at hlab
    exact (label_ne_zero_and_abs_lt hrn hcol hcands (h ▸ hA')).1 (by omega)
  obtain ⟨S, hS, T, hT, hSne, hST, hc⟩ := exists_disjoint_col_eq hcol hcands hA'
    (signSpecializes_iff.2 fun a => signSpecializes_iff.1 hAB (e a)) hne hlab
  have hadj : (kneserGraphOf 𝓕).Adj ⟨S, hS⟩ ⟨T, hT⟩ := (kneserGraphOf_adj_iff_disjoint hSne).2 hST
  exact C.valid hadj (Fin.ext (by simpa [col, hS, hT] using hc))

/-- **Dol'nikov's theorem.** Let `𝓕` be a family of nonempty finite subsets of `α` whose Kneser
graph `kneserGraphOf 𝓕` is `r`-colourable. Then there are a set `Y` of at most `r` points and a
2-colouring `c : α → Bool` such that every member of `𝓕` disjoint from `Y` contains two points of
different colours. The ground set `α` may be infinite. In terms of the 2-colourability defect, this
is `twoColorabilityDefect_le_chromaticNumber`. -/
theorem dolnikov {𝓕 : Set (Finset α)} (h𝓕 : ∀ S ∈ 𝓕, S.Nonempty) {r : ℕ}
    (hr : (kneserGraphOf 𝓕).Colorable r) :
    ∃ Y : Finset α, #Y ≤ r ∧
      ∃ c : α → Bool, ∀ S ∈ 𝓕, Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b := by
  classical
  -- the finite case for the members of `𝓕` inside a finite set `A`
  have hfin (A : Finset α) : ∃ Y : Finset α, #Y ≤ r ∧ ∃ c : α → Bool,
      ∀ S ∈ 𝓕, S ⊆ A → Disjoint S Y → ∃ a ∈ S, ∃ b ∈ S, c a ≠ c b := by
    obtain ⟨Y, hY, c, hc⟩ := dolnikov_of_finite (α := A)
      (𝓕 := {T | T.map (.subtype (· ∈ A)) ∈ 𝓕}) (fun T hT => map_nonempty.1 (h𝓕 _ hT))
      (hr.of_hom ((Function.Embedding.subtype (· ∈ A)).kneserGraphOfEmbedding fun _ h => h).toHom)
    refine ⟨Y.map (.subtype (· ∈ A)), by rwa [card_map],
      fun a => if h : a ∈ A then c ⟨a, h⟩ else true, fun S hS hSA hSY => ?_⟩
    obtain ⟨T, rfl⟩ : ∃ T : Finset A, T.map (.subtype (· ∈ A)) = S :=
      ⟨S.subtype (· ∈ A), subtype_map_of_mem fun a ha => hSA ha⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hc T hS ((disjoint_map _).1 hSY)
    exact ⟨a, mem_map_of_mem _ ha, b, mem_map_of_mem _ hb, by simpa using hab⟩
  choose Y hY c hc using hfin
  -- select a removed set and a colouring that agree on each finite set with those of a larger one
  obtain ⟨χ, hχ⟩ := Finset.rado_selection fun A a => (decide (a ∈ Y A), c A a)
  have hcard (s : Finset α) (hs : ∀ a ∈ s, (χ a).1 = true) : #s ≤ r := by
    obtain ⟨A, -, hA⟩ := hχ s
    exact (card_le_card fun a ha => by simpa [hA a ha] using hs a ha).trans (hY A)
  have hfinite : {a | (χ a).1 = true}.Finite := by
    by_contra h
    obtain ⟨s, hs, hsr⟩ := Set.Infinite.exists_subset_card_eq h (r + 1)
    have := hcard s fun a ha => hs ha
    omega
  refine ⟨hfinite.toFinset, hcard _ fun a ha => by simpa using ha, fun a => (χ a).2,
    fun S hS hSY => ?_⟩
  obtain ⟨A, hSA, hA⟩ := hχ S
  obtain ⟨a, ha, b, hb, hab⟩ := hc A S hS hSA <| disjoint_left.2 fun a ha => by
    simpa [hA a ha] using disjoint_left.1 hSY ha
  exact ⟨a, ha, b, hb, by simpa only [hA a ha, hA b hb] using hab⟩

/-- **Dol'nikov's theorem**, in terms of the 2-colourability defect: for a family `𝓕` of nonempty
finite sets, the defect is at most the chromatic number of the Kneser graph of `𝓕`. -/
theorem twoColorabilityDefect_le_chromaticNumber {𝓕 : Set (Finset α)} (h𝓕 : ∅ ∉ 𝓕) :
    𝓕.twoColorabilityDefect ≤ (kneserGraphOf 𝓕).chromaticNumber := by
  rw [chromaticNumber_eq_biInf]
  exact le_iInf₂ fun _ hr => Set.twoColorabilityDefect_le_natCast_iff.2 <|
    dolnikov (fun _ hS => ne_empty_iff_nonempty.1 fun h => h𝓕 (h ▸ hS)) hr

end TauCeti
