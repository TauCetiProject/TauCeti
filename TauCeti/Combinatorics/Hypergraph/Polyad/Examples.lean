/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.TopRegular
import TauCeti.Combinatorics.Hypergraph.PairColor.Const
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples of polyads, subpolyads and top regularity

On four vertices with one vertex cell and one pair color, keep only the zero-one pairs
`(0, 1)` and `(1, 2)` while leaving the other two pair graphs unchanged. The triples `(0, 1, 3)`
and `(1, 2, 3)` survive, but `(0, 2, 3)` does not. No restriction of the three vertex cells can
have this support: keeping the first two triples forces the third into any vertex box.

On six vertices with the cells `{0, 1}`, `{2, 3}`, `{4, 5}` and one pair color, the polyad on the
three cells has `8` triples. Color a triple with `a` when it contains `0` and with `b ≠ a`
otherwise. Then both colors have relative density `1 / 2` over the polyad. The subpolyad keeping
the role-zero-one pairs `(0, 2)`, `(0, 3)` and `(1, 2)` has `6` triples, `4` of them colored `a`,
and its support is no vertex box. The vertex restriction to `{0}`, `{2, 3}`, `{4, 5}` carries half
of the support with density one in `a`. So at every positive rank `r` the coloring is
`(δ, r)`-top-regular over the polyad exactly when `1 / 2 ≤ δ`. With a third color in the palette,
that color has density zero on every union of subpolyads, so a test of that color alone would
pass at every `δ ≥ 0`: top regularity must test every color.
-/

open Finset

namespace TauCeti

private def oneCell : PairSkeleton3 Unit (Fin 4) where
  vertexPart := Finpartition.indiscrete univ_nonempty.ne_empty
  pairColors := .const ()

private def fullPolyad : Polyad3 oneCell where
  c₀ := univ
  c₁ := univ
  c₂ := univ
  hc₀ := by simp [oneCell]
  hc₁ := by simp [oneCell]
  hc₂ := by simp [oneCell]
  color₀₁ := ()
  color₀₂ := ()
  color₁₂ := ()

private noncomputable def pruned : Subpolyad3 fullPolyad where
  pair₀₁ := fullPolyad.pairSupport₀₁.filter fun p ↦ p.val = (0, 1) ∨ p.val = (1, 2)
  pair₀₂ := fullPolyad.pairSupport₀₂
  pair₁₂ := fullPolyad.pairSupport₁₂
  pair₀₁_sub := filter_subset _ _
  pair₀₂_sub := Subset.rfl
  pair₁₂_sub := Subset.rfl

private def triple013 : {x : Fin 3 → Fin 4 // Function.Injective x} :=
  ⟨![0, 1, 3], by decide⟩

private def triple123 : {x : Fin 3 → Fin 4 // Function.Injective x} :=
  ⟨![1, 2, 3], by decide⟩

private def triple023 : {x : Fin 3 → Fin 4 // Function.Injective x} :=
  ⟨![0, 2, 3], by decide⟩

private theorem triple013_mem : triple013 ∈ pruned.support := by
  rw [Subpolyad3.mem_support_iff_coordPair_mem]
  simp [pruned, fullPolyad, oneCell, triple013, coe_coordPair]

private theorem triple123_mem : triple123 ∈ pruned.support := by
  rw [Subpolyad3.mem_support_iff_coordPair_mem]
  simp [pruned, fullPolyad, oneCell, triple123, coe_coordPair]

private theorem triple023_notMem : triple023 ∉ pruned.support := by
  rw [Subpolyad3.mem_support_iff_coordPair_mem]
  simp [pruned, triple023, coe_coordPair]

/-- Subpolyad supports cannot in general be obtained by restricting the vertex cells. -/
public theorem exists_subpolyad_not_vertex_box :
    ∃ (S : PairSkeleton3 Unit (Fin 4)) (P : Polyad3 S) (Q : Subpolyad3 P),
      ∀ a₀ a₁ a₂ : Finset (Fin 4),
        Q.support ≠ (Subpolyad3.ofSubcells P a₀ a₁ a₂).support := by
  refine ⟨oneCell, fullPolyad, pruned, ?_⟩
  intro a₀ a₁ a₂ h
  have h013 := triple013_mem
  have h123 := triple123_mem
  rw [h, Subpolyad3.mem_ofSubcells_support] at h013 h123
  apply triple023_notMem
  rw [h, Subpolyad3.mem_ofSubcells_support]
  refine ⟨?_, h013.2.1, h123.2.2.1, h013.2.2.2⟩
  simp [fullPolyad, oneCell, triple023, PairColorSystem.colorOfPair_of_ne]

example : (Subpolyad3.ofSubcells fullPolyad {0} {1} {3}).support = {triple013} := by
  ext x
  simp only [Subpolyad3.mem_ofSubcells_support, mem_singleton]
  constructor
  · rintro ⟨_, h₀, h₁, h₂⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp_all [triple013]
  · rintro rfl
    exact ⟨pruned.support_subset triple013_mem, by decide, by decide, by decide⟩

/-! ### A polyad on six vertices and its top-regularity threshold -/

/-- Three vertex cells `{0, 1}`, `{2, 3}` and `{4, 5}` of six vertices. -/
private def sixCells : Finpartition (univ : Finset (Fin 6)) where
  parts := {{0, 1}, {2, 3}, {4, 5}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

private def sixSkeleton : PairSkeleton3 Unit (Fin 6) where
  vertexPart := sixCells
  pairColors := .const ()

/-- The polyad on the three cells of `sixSkeleton`. -/
private def sixPolyad : Polyad3 sixSkeleton where
  c₀ := {0, 1}
  c₁ := {2, 3}
  c₂ := {4, 5}
  hc₀ := by simp [sixSkeleton, sixCells]
  hc₁ := by simp [sixSkeleton, sixCells]
  hc₂ := by simp [sixSkeleton, sixCells]
  color₀₁ := ()
  color₀₂ := ()
  color₁₂ := ()

/-- With one pair color, the support of `sixPolyad` is cut out by the three cells. -/
private theorem mem_sixPolyad_support (x : {x : Fin 3 → Fin 6 // Function.Injective x}) :
    x ∈ sixPolyad.support ↔
      x.val 0 ∈ ({0, 1} : Finset (Fin 6)) ∧ x.val 1 ∈ ({2, 3} : Finset (Fin 6)) ∧
        x.val 2 ∈ ({4, 5} : Finset (Fin 6)) := by
  have h₀₁ := x.property.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h₀₂ := x.property.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h₁₂ := x.property.ne (show (1 : Fin 3) ≠ 2 by decide)
  simp [sixPolyad, sixSkeleton, h₀₁, h₀₂, h₁₂]

/-- The coordinate triples with one coordinate in each cell of `sixPolyad`. -/
private def cellProduct : Finset (Fin 6 × Fin 6 × Fin 6) :=
  ({0, 1} : Finset (Fin 6)) ×ˢ ({2, 3} : Finset (Fin 6)) ×ˢ ({4, 5} : Finset (Fin 6))

private theorem injective_of_mem_cellProduct {q : Fin 6 × Fin 6 × Fin 6}
    (hq : q ∈ cellProduct) : Function.Injective ![q.1, q.2.1, q.2.2] := by
  simp only [cellProduct, mem_product, mem_insert, mem_singleton] at hq
  obtain ⟨h₀ | h₀, h₁ | h₁, h₂ | h₂⟩ := hq <;> rw [h₀, h₁, h₂] <;> decide

/-- Counting the supported triples of `sixPolyad` with a property of their coordinates reduces to
counting points of `cellProduct`. -/
private theorem card_filter_sixPolyad_support (p : Fin 6 × Fin 6 × Fin 6 → Prop)
    [DecidablePred p] :
    #{x ∈ sixPolyad.support | p (x.val 0, x.val 1, x.val 2)} = #{q ∈ cellProduct | p q} := by
  refine card_bij' (fun x _ ↦ (x.val 0, x.val 1, x.val 2))
    (fun q hq ↦ ⟨![q.1, q.2.1, q.2.2], injective_of_mem_cellProduct (mem_filter.1 hq).1⟩)
    (fun x hx ↦ ?_) (fun q hq ↦ ?_) (fun x _ ↦ ?_) (fun q _ ↦ by simp)
  · rw [mem_filter, mem_sixPolyad_support] at hx
    simpa [cellProduct, mem_filter] using hx
  · rw [mem_filter] at hq ⊢
    rw [mem_sixPolyad_support]
    simpa [cellProduct] using hq
  · apply Subtype.ext
    funext i
    fin_cases i <;> simp

private theorem card_sixPolyad_support : #sixPolyad.support = 8 := by
  simpa using (card_filter_sixPolyad_support fun _ ↦ True).trans (by decide)

/-- An injective triple of vertices of `Fin 6`, listed by its three coordinates. -/
private def triple (u v w : Fin 6) (h : Function.Injective ![u, v, w] := by decide) :
    {x : Fin 3 → Fin 6 // Function.Injective x} :=
  ⟨![u, v, w], h⟩

/-- The vertex restriction of `sixPolyad` to `{0}` and the other two cells. -/
private noncomputable def boxZero : Subpolyad3 sixPolyad :=
  Subpolyad3.ofSubcells sixPolyad {0} {2, 3} {4, 5}

private theorem card_boxZero_support : #boxZero.support = 4 := by
  rw [boxZero, Subpolyad3.support_ofSubcells]
  exact (card_filter_sixPolyad_support fun q ↦ q.1 ∈ ({0} : Finset (Fin 6)) ∧
    q.2.1 ∈ ({2, 3} : Finset (Fin 6)) ∧ q.2.2 ∈ ({4, 5} : Finset (Fin 6))).trans (by decide)

/-- The subpolyad of `sixPolyad` keeping the role-zero-one pairs `(0, 2)`, `(0, 3)` and `(1, 2)`
and the whole of the other two pair graphs. -/
private noncomputable def threePairs : Subpolyad3 sixPolyad where
  pair₀₁ := sixPolyad.pairSupport₀₁.filter fun p ↦
    p.val = (0, 2) ∨ p.val = (0, 3) ∨ p.val = (1, 2)
  pair₀₂ := sixPolyad.pairSupport₀₂
  pair₁₂ := sixPolyad.pairSupport₁₂
  pair₀₁_sub := filter_subset _ _
  pair₀₂_sub := Subset.rfl
  pair₁₂_sub := Subset.rfl

private theorem support_threePairs : threePairs.support = {x ∈ sixPolyad.support |
    (x.val 0, x.val 1) = (0, 2) ∨ (x.val 0, x.val 1) = (0, 3) ∨
      (x.val 0, x.val 1) = (1, 2)} := by
  ext x
  rw [Subpolyad3.mem_support, mem_filter]
  simp only [threePairs, mem_filter, coe_coordPair]
  constructor
  · rintro ⟨hx, ⟨-, h⟩, -, -⟩
    exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, ⟨coordPair_mem_pairSupport₀₁ hx, h⟩, coordPair_mem_pairSupport₀₂ hx,
      coordPair_mem_pairSupport₁₂ hx⟩

private theorem card_threePairs_support : #threePairs.support = 6 := by
  rw [support_threePairs]
  exact (card_filter_sixPolyad_support fun q ↦
    (q.1, q.2.1) = (0, 2) ∨ (q.1, q.2.1) = (0, 3) ∨ (q.1, q.2.1) = (1, 2)).trans (by decide)

/-- The support of `threePairs` is not the support of any vertex restriction: a vertex box
containing the triples `(0, 3, 4)` and `(1, 2, 4)` also contains `(1, 3, 4)`. -/
private theorem threePairs_support_ne_ofSubcells (a₀ a₁ a₂ : Finset (Fin 6)) :
    threePairs.support ≠ (Subpolyad3.ofSubcells sixPolyad a₀ a₁ a₂).support := by
  intro h
  have h034 : triple 0 3 4 ∈ threePairs.support := by
    rw [support_threePairs, mem_filter, mem_sixPolyad_support]
    decide
  have h124 : triple 1 2 4 ∈ threePairs.support := by
    rw [support_threePairs, mem_filter, mem_sixPolyad_support]
    decide
  have h134 : triple 1 3 4 ∉ threePairs.support := by
    rw [support_threePairs, mem_filter, not_and]
    exact fun _ ↦ by decide
  rw [h, Subpolyad3.mem_ofSubcells_support] at h034 h124 h134
  simp only [triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    at h034 h124 h134
  exact h134 ⟨by rw [mem_sixPolyad_support]; decide, h124.2.1, h034.2.2.1, h034.2.2.2⟩

variable {κ : Type*}

/-- The coloring giving a triple the color `a` when it contains the vertex `0`, and `b`
otherwise. -/
private def markZero (a b : κ) : Colored3Graph κ (Fin 6) :=
  ⟨fun s ↦ if (0 : Fin 6) ∈ (s : Finset (Fin 6)) then a else b⟩

/-- Inside `sixPolyad` only the role-zero vertex can be `0`. -/
private theorem color_markZero {a b : κ} {x : {x : Fin 3 → Fin 6 // Function.Injective x}}
    (hx : x ∈ sixPolyad.support) :
    (markZero a b).color (Set.powersetCard.ofFinEmb 3 (Fin 6) ⟨x.val, x.property⟩) =
      if x.val 0 = 0 then a else b := by
  rw [mem_sixPolyad_support] at hx
  obtain ⟨-, h₁, h₂⟩ := hx
  have h₁ : x.val 1 ≠ 0 := by intro h; simp [h] at h₁
  have h₂ : x.val 2 ≠ 0 := by intro h; simp [h] at h₂
  simp only [markZero, Set.powersetCard.val_ofFinEmb_fin_three]
  simp [h₁.symm, h₂.symm, eq_comm (a := (0 : Fin 6))]

variable [DecidableEq κ] {a b c : κ}

/-- The triples of a set of supported triples with color `a` are those with `0` at role zero. -/
private theorem filter_color_markZero_left (hab : a ≠ b)
    {U : Finset {x : Fin 3 → Fin 6 // Function.Injective x}} (hU : U ⊆ sixPolyad.support) :
    {x ∈ U |
        (markZero a b).color (Set.powersetCard.ofFinEmb 3 (Fin 6) ⟨x.val, x.property⟩) = a} =
      {x ∈ U | x.val 0 = 0} := by
  refine filter_congr fun x hx ↦ ?_
  rw [color_markZero (hU hx)]
  split_ifs with h <;> simp [h, hab.symm]

/-- The triples of a set of supported triples with color `b` are those avoiding `0`. -/
private theorem filter_color_markZero_right (hab : a ≠ b)
    {U : Finset {x : Fin 3 → Fin 6 // Function.Injective x}} (hU : U ⊆ sixPolyad.support) :
    {x ∈ U |
        (markZero a b).color (Set.powersetCard.ofFinEmb 3 (Fin 6) ⟨x.val, x.property⟩) = b} =
      {x ∈ U | x.val 0 ≠ 0} := by
  refine filter_congr fun x hx ↦ ?_
  rw [color_markZero (hU hx)]
  split_ifs with h <;> simp [h, hab]

/-- A color other than `a` and `b` has density zero on every set of triples. -/
private theorem relDensityOn_markZero_of_ne (hca : c ≠ a) (hcb : c ≠ b)
    (U : Finset {x : Fin 3 → Fin 6 // Function.Injective x}) :
    (markZero a b).relDensityOn c U = 0 := by
  rw [Colored3Graph.relDensityOn_def, filter_false_of_mem fun x _ ↦ ?_, card_empty]
  · simp
  · simp only [markZero]
    split_ifs
    · exact Ne.symm hca
    · exact Ne.symm hcb

private theorem relativeDensity_markZero_left (hab : a ≠ b) :
    (markZero a b).relativeDensity a sixPolyad = 1 / 2 := by
  have h : #{x ∈ sixPolyad.support | x.val 0 = 0} = 4 :=
    (card_filter_sixPolyad_support fun q ↦ q.1 = 0).trans (by decide)
  rw [Colored3Graph.relativeDensity_def, Colored3Graph.relDensityOn_def,
    filter_color_markZero_left hab Subset.rfl, h, card_sixPolyad_support]
  norm_num

private theorem relativeDensity_markZero_right (hab : a ≠ b) :
    (markZero a b).relativeDensity b sixPolyad = 1 / 2 := by
  have h : #{x ∈ sixPolyad.support | x.val 0 ≠ 0} = 4 :=
    (card_filter_sixPolyad_support fun q ↦ q.1 ≠ 0).trans (by decide)
  rw [Colored3Graph.relativeDensity_def, Colored3Graph.relDensityOn_def,
    filter_color_markZero_right hab Subset.rfl, h, card_sixPolyad_support]
  norm_num

/-- Every triple of `boxZero` contains `0`, so it has density one in the color `a`. -/
private theorem relDensityOn_markZero_boxZero (hab : a ≠ b) :
    (markZero a b).relDensityOn a boxZero.support = 1 := by
  rw [Colored3Graph.relDensityOn_def, filter_color_markZero_left hab boxZero.support_subset,
    filter_true_of_mem fun x hx ↦ ?_, card_boxZero_support]
  · norm_num
  · rw [boxZero, Subpolyad3.mem_ofSubcells_support] at hx
    simpa using hx.2.1

/-- Four of the six triples of `threePairs` contain `0`. -/
private theorem relDensityOn_markZero_threePairs (hab : a ≠ b) :
    (markZero a b).relDensityOn a threePairs.support = 2 / 3 := by
  rw [Colored3Graph.relDensityOn_def, filter_color_markZero_left hab threePairs.support_subset,
    card_threePairs_support, support_threePairs, filter_filter]
  have h : #{x ∈ sixPolyad.support | ((x.val 0, x.val 1) = (0, 2) ∨
      (x.val 0, x.val 1) = (0, 3) ∨ (x.val 0, x.val 1) = (1, 2)) ∧ x.val 0 = 0} = 4 :=
    (card_filter_sixPolyad_support fun q ↦
      ((q.1, q.2.1) = (0, 2) ∨ (q.1, q.2.1) = (0, 3) ∨ (q.1, q.2.1) = (1, 2)) ∧ q.1 = 0).trans
      (by decide)
  rw [h]
  norm_num

/-- **The top-regularity threshold of `sixPolyad`.** At every positive rank, the coloring marking
the triples through `0` with `a` and the others with `b` is `(δ, r)`-top-regular over
`sixPolyad` exactly when `1 / 2 ≤ δ`. -/
private theorem isTopRegularOverPolyad_markZero_iff (hab : a ≠ b) {δ : ℝ} {r : ℕ}
    (hr : 1 ≤ r) :
    (markZero a b).IsTopRegularOverPolyad sixPolyad δ r ↔ 1 / 2 ≤ δ := by
  refine ⟨fun h ↦ ?_, fun hδ ↦ Colored3Graph.isTopRegularOverPolyad_iff.2 fun c Q _ ↦ ?_⟩
  · -- Below `1 / 2`, the vertex restriction `boxZero` carries half of the support with density
    -- one in `a`, against `1 / 2` over the polyad.
    by_contra! hδ
    have hbox := Colored3Graph.isTopRegularOverPolyad_one_iff.1 (h.of_rank_le hr) a boxZero
      (by rw [card_sixPolyad_support, card_boxZero_support]; push_cast; linarith)
    rw [relDensityOn_markZero_boxZero hab, relativeDensity_markZero_left hab] at hbox
    norm_num at hbox
    linarith
  · have h₀ := (markZero a b).relDensityOn_nonneg c (Subpolyad3.unionSupport Q)
    have h₁ := (markZero a b).relDensityOn_le_one c (Subpolyad3.unionSupport Q)
    -- Both colors `a` and `b` have density `1 / 2` over the polyad, so no density in `[0, 1]`
    -- deviates from it by more than `δ`; every other color has density zero everywhere.
    have hhalf (t : ℚ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
        |(t : ℝ) - ((1 / 2 : ℚ) : ℝ)| ≤ δ := by
      have ht₀' : (0 : ℝ) ≤ t := mod_cast ht₀
      have ht₁' : (t : ℝ) ≤ 1 := mod_cast ht₁
      rw [abs_le]
      push_cast
      constructor <;> linarith
    obtain rfl | hca := eq_or_ne c a
    · rw [relativeDensity_markZero_left hab]
      exact hhalf _ h₀ h₁
    obtain rfl | hcb := eq_or_ne c b
    · rw [relativeDensity_markZero_right hab]
      exact hhalf _ h₀ h₁
    rw [relDensityOn_markZero_of_ne hca hcb, Colored3Graph.relativeDensity_def,
      relDensityOn_markZero_of_ne hca hcb]
    norm_num
    linarith

/-! Color a triple red (`true`) when it contains `0` and blue (`false`) otherwise. The polyad on
the three cells has `8` triples, half of them red. The subpolyad `threePairs` has `6` triples,
`4` of them red, and its support is no vertex box. The coloring is `(δ, 1)`-top-regular over the
polyad exactly when `δ ≥ 1 / 2`. -/

example : #sixPolyad.support = 8 := card_sixPolyad_support

example : (markZero true false).relativeDensity true sixPolyad = 1 / 2 :=
  relativeDensity_markZero_left (by decide)

example : #threePairs.support = 6 := card_threePairs_support

example : (markZero true false).relDensityOn true threePairs.support = 2 / 3 :=
  relDensityOn_markZero_threePairs (by decide)

example (a₀ a₁ a₂ : Finset (Fin 6)) :
    threePairs.support ≠ (Subpolyad3.ofSubcells sixPolyad a₀ a₁ a₂).support :=
  threePairs_support_ne_ofSubcells a₀ a₁ a₂

example (δ : ℝ) : (markZero true false).IsTopRegularOverPolyad sixPolyad δ 1 ↔ 1 / 2 ≤ δ :=
  isTopRegularOverPolyad_markZero_iff (by decide) le_rfl

/-! With the palette `Fin 3`, read as red `0`, blue `1` and green `2`, color a triple blue when it
contains `0` and green otherwise. Red has density zero on every union of subpolyads and over the
polyad, so a condition testing only red would accept this coloring. The vertex restriction
`boxZero` carries half of the support with blue density `1`, against `1 / 2` over the polyad, so
the coloring is not `(δ, 1)`-top-regular for `δ < 1 / 2`. -/

example {r : ℕ} (Q : Fin r → Subpolyad3 sixPolyad) :
    (markZero (1 : Fin 3) 2).relDensityOn 0 (Subpolyad3.unionSupport Q) =
      (markZero (1 : Fin 3) 2).relativeDensity 0 sixPolyad := by
  rw [Colored3Graph.relativeDensity_def, relDensityOn_markZero_of_ne (by decide) (by decide),
    relDensityOn_markZero_of_ne (by decide) (by decide)]

example : #boxZero.support * 2 = #sixPolyad.support := by
  rw [card_boxZero_support, card_sixPolyad_support]

example : (markZero (1 : Fin 3) 2).relDensityOn 1 boxZero.support = 1 :=
  relDensityOn_markZero_boxZero (by decide)

example {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬(markZero (1 : Fin 3) 2).IsTopRegularOverPolyad sixPolyad δ 1 :=
  fun h ↦ hδ.not_ge ((isTopRegularOverPolyad_markZero_iff (by decide) le_rfl).1 h)

end TauCeti
