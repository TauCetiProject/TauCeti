/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Sentence.Basic
public import TauCeti.SetTheory.Descriptive.Antichain
import TauCeti.Data.Set.Countable
import TauCeti.ModelTheory.RelationalConfiguration.LopezEscobar
import TauCeti.SetTheory.Descriptive.Silver
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Sentence-spectrum characterization of thinness and single-sentence splits

On a countable carrier `V`, this module characterizes when a set
`C : Set (RelationalConfiguration L V)` carries no Cantor antichain or is thin for isomorphism in
terms of `L_{ω₁ω}` sentence truth sequences (`sentenceTheory`):

1. **Sentence-spectrum characterization.** In an arbitrary relational vocabulary, if every countable
   sequence `θ : ℕ → L.Sentenceω` realizes only countably many truth sequences on `C`, then `C`
   carries no Cantor antichain for isomorphism
   (`not_hasCantorAntichainOn_of_forall_countable_image_sentenceTheory`). When `L` has countably
   many relation symbols of each arity, `C` is thin
   (`isThinOn_of_forall_countable_image_sentenceTheory`), and for Borel `C` this characterizes
   thinness (`isThinOn_iff_countable_image_sentenceTheory`). Neither measurability nor isomorphism
   invariance of `C` is required for the reverse direction.
2. **Single-sentence splits.** If `classOf : C → Q` presents `C` so that truth of `L_{ω₁ω}`
   sentences factors through `classOf` and every single sentence has a truth side meeting only
   countably many points of `Q`, then every countable sentence list realizes countably many truth
   sequences on `C` (`countable_image_sentenceTheory_of_splits_along`), so `C` carries no Cantor
   antichain in an arbitrary relational vocabulary (`not_hasCantorAntichainOn_of_splits_along`,
   `not_hasCantorAntichainOn_of_holds_splits`, `not_hasCantorAntichainOn_of_sentence_splits`, and
   `not_hasCantorAntichainOn_modelsOf_of_countable_quotient_inf_or_not`), and `C` is thin when `L`
   is countable (`isThinOn_of_splits_along`, `isThinOn_of_holds_splits`,
   `isThinOn_of_sentence_splits`, and `isThinOn_modelsOf_of_countable_quotient_inf_or_not`). Neither
   measurability nor isomorphism invariance of `C`, nor any topology, σ-algebra, or surjectivity on
   `Q`, is assumed.

## Main results

* Sentence-spectrum criteria in `TauCeti.RelationalConfiguration`:
  `not_hasCantorAntichainOn_of_forall_countable_image_sentenceTheory` and
  `isThinOn_iff_countable_image_sentenceTheory`.
* Cantor-antichain exclusion from single-sentence countable splits in arbitrary vocabularies:
  `TauCeti.RelationalConfiguration.not_hasCantorAntichainOn_of_splits_along`,
  `not_hasCantorAntichainOn_of_holds_splits`, `not_hasCantorAntichainOn_of_sentence_splits`, and
  `not_hasCantorAntichainOn_modelsOf_of_countable_quotient_inf_or_not`.
* Thinness from single-sentence countable splits:
  `TauCeti.RelationalConfiguration.isThinOn_of_splits_along`,
  `isThinOn_of_holds_splits`, `isThinOn_of_sentence_splits`, and
  `isThinOn_modelsOf_of_countable_quotient_inf_or_not`.

## References

* E. G. K. López-Escobar, *An interpolation theorem for denumerably long formulas*, Fundamenta
  Mathematicae **57** (1965), 253–272.
* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge University
  Press, 2016, Chapters 4–5.
* S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2009, Chapters 5 and 11.
-/

public section

universe u v w uι uκ

open Cardinal FirstOrder FirstOrder.Language MeasureTheory Set

namespace TauCeti.RelationalConfiguration

/-! ### Sentence-spectrum characterization of thinness -/

section ThinSpectrum

variable {L : Language.{u, v}} [L.IsRelational]
variable {V : Type w} [Countable V] {ι : Type uι} {κ : Type uκ}

/-- If every countable sequence of `L_{ω₁ω}` sentences realizes only countably many truth sequences
on `C`, then `C` carries no Cantor antichain for isomorphism. Neither measurability nor invariance
of `C`, nor vocabulary countability of `L`, is required. -/
theorem not_hasCantorAntichainOn_of_forall_countable_image_sentenceTheory
    {C : Set (RelationalConfiguration L V)}
    (h : ∀ θ : ℕ → L.Sentenceω, (sentenceTheory θ '' C).Countable) :
    ¬ (isoSetoid L V).HasCantorAntichainOn C := by
  intro hcantor
  obtain ⟨f, hf_cont, hfC, hf_ne⟩ := Setoid.hasCantorAntichainOn_iff.1 hcantor
  -- Separate the images of the `true` and `false` cylinders at each coordinate `n` continuously.
  let cyl (b : Bool) (n : ℕ) : Set (ℕ → Bool) := (fun x => x n) ⁻¹' {b}
  have hcyl_open (b : Bool) (n : ℕ) : IsOpen (cyl b n) :=
    (isOpen_discrete {b}).preimage (continuous_apply n)
  have hsep (n : ℕ) : ∃ φ : L.Sentenceω,
      f '' cyl true n ⊆ modelsOf φ ∧ Disjoint (f '' cyl false n) (modelsOf φ) := by
    refine exists_sentence_separating_of_forall_not_isoSetoid
      ((hcyl_open true n).analyticSet_image hf_cont)
      ((hcyl_open false n).analyticSet_image hf_cont) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hf_ne x y fun hxy => by simp_all [cyl]
  choose θ hθ_true hθ_false using hsep
  have hθ (x : ℕ → Bool) : sentenceTheory θ (f x) = x := by
    ext n
    cases hx : x n
    · exact sentenceTheory_eq_false_iff.2 <|
        disjoint_left.1 (hθ_false n) ⟨x, hx, rfl⟩
    · exact sentenceTheory_eq_true_iff.2 <|
        hθ_true n ⟨x, hx, rfl⟩
  have huniv : (univ : Set (ℕ → Bool)).Countable :=
    (h θ).mono (by rintro x -; exact ⟨f x, hfC x, hθ x⟩)
  exact (by simpa using aleph0_lt_continuum : ℵ₀ < #(ℕ → Bool)).not_ge
    (mk_le_aleph0_iff.2 (countable_univ_iff.1 huniv))

variable [∀ n, Countable (L.Relations n)]

/-- If every countable sequence of `L_{ω₁ω}` sentences realizes only countably many truth sequences
on `C`, then `C` is thin for isomorphism. No measurability or invariance of `C` is required. -/
theorem isThinOn_of_forall_countable_image_sentenceTheory
    {C : Set (RelationalConfiguration L V)}
    (h : ∀ θ : ℕ → L.Sentenceω, (sentenceTheory θ '' C).Countable) :
    (isoSetoid L V).IsThinOn C :=
  Setoid.isThinOn_iff_not_hasCantorAntichainOn.2
    (not_hasCantorAntichainOn_of_forall_countable_image_sentenceTheory h)

/-- On a thin Borel set `C`, every countable family of infinitary sentences with countable
branching realizes only countably many truth sequences. -/
theorem countable_image_sentenceTheory_of_isThinOn [Countable ι] [Countable κ]
    {C : Set (RelationalConfiguration L V)} (hC : MeasurableSet C)
    (hthin : (isoSetoid L V).IsThinOn C) (θ : ι → L.SentenceInf κ) :
    (sentenceTheory θ '' C).Countable := by
  let g : C → ι → Bool := fun c => sentenceTheory θ c.val
  let F : Setoid C := Setoid.ker g
  have hg : Measurable g := (measurable_sentenceTheory θ).comp measurable_subtypeVal
  have hF_meas : MeasurableSet {p : C × C | F p.1 p.2} := by
    simp only [F, Setoid.ker_def]
    exact measurableSet_eq_fun (hg.comp measurable_fst) (hg.comp measurable_snd)
  have hcount : Countable (Quotient F) :=
    hthin.countable_quotient_of_measurableSet hC F
      (fun _ _ hxy => sentenceTheory_eq_of_isoSetoid hxy θ) hF_meas
  have hrange : Countable (range g) := Countable.of_equiv _ (Setoid.quotientKerEquivRange g)
  rw [Set.image_eq_range]
  exact Set.countable_coe_iff.1 hrange

/-- **Sentence-spectrum characterization of thinness.** On a countable carrier in a countable
relational vocabulary, a Borel set `C` of configurations is thin for isomorphism if and only if
every countable sequence `θ : ℕ → L.Sentenceω` realizes only countably many truth sequences on `C`.
No isomorphism invariance of `C` is assumed. -/
theorem isThinOn_iff_countable_image_sentenceTheory
    {C : Set (RelationalConfiguration L V)} (hC : MeasurableSet C) :
    (isoSetoid L V).IsThinOn C ↔ ∀ θ : ℕ → L.Sentenceω, (sentenceTheory θ '' C).Countable :=
  ⟨fun hthin θ => countable_image_sentenceTheory_of_isThinOn hC hthin θ,
    isThinOn_of_forall_countable_image_sentenceTheory⟩

end ThinSpectrum

/-! ### Single-sentence countable splits -/

section Splits

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} {ι : Type uι}

/-- If a presentation `classOf : C → Q` determines the truth of `L_{ω₁ω}` sentences on `C` and
every single sentence has a truth side meeting only countably many points of `Q`, then every
countable family `θ : ι → L.Sentenceω` realizes only countably many truth sequences on `C`. No
topology, σ-algebra, or surjectivity on `Q`, and no measurability, invariance, or vocabulary
countability on `C` or `L`, is required. -/
theorem countable_image_sentenceTheory_of_splits_along [Countable ι]
    {C : Set (RelationalConfiguration L V)} {Q : Type*} (classOf : C → Q)
    (htruth : ∀ ⦃c d : C⦄, classOf c = classOf d → ∀ φ : L.Sentenceω,
      c.val ∈ modelsOf φ ↔ d.val ∈ modelsOf φ)
    (hsplit : ∀ φ : L.Sentenceω,
      (classOf '' {c : C | c.val ∈ modelsOf φ}).Countable ∨
        (classOf '' {c : C | c.val ∉ modelsOf φ}).Countable)
    (θ : ι → L.Sentenceω) :
    (sentenceTheory θ '' C).Countable := by
  have hfac : Function.FactorsThrough (fun c : C => sentenceTheory θ c.val)
      (rangeFactorization classOf) := fun _ _ h =>
    sentenceTheory_eq_iff.2 fun i => htruth (congrArg Subtype.val h) (θ i)
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).1 hfac
  have hg_count : (range g).Countable := by
    refine countable_range_of_splits g (fun _ _ h => funext fun i => Bool.eq_iff_iff.2 (h i))
      fun i => (hsplit (θ i)).imp ?_ ?_
    · refine fun h => (h.preimage Subtype.val_injective).mono fun q hq => ?_
      obtain ⟨c, rfl⟩ := rangeFactorization_surjective q
      exact ⟨c, sentenceTheory_eq_true_iff.1 (congrFun hg c ▸ hq), rfl⟩
    · refine fun h => (h.preimage Subtype.val_injective).mono fun q hq => ?_
      obtain ⟨c, rfl⟩ := rangeFactorization_surjective q
      exact ⟨c, sentenceTheory_eq_false_iff.1 (Bool.eq_false_iff.2 (congrFun hg c ▸ hq)), rfl⟩
  rw [Set.image_eq_range, hg, rangeFactorization_surjective.range_comp]
  exact hg_count

/-- **Cantor-antichain exclusion from single-sentence splits along a presentation.** On a countable
carrier `V` in an arbitrary relational vocabulary, if `classOf : C → Q` determines `L_{ω₁ω}` truth
on `C` and every sentence has a truth side with countably many images in `Q`, then `C` carries no
Cantor antichain for isomorphism. Neither measurability, invariance, or vocabulary countability, nor
any structure or surjectivity on `Q`, is assumed. -/
theorem not_hasCantorAntichainOn_of_splits_along [Countable V]
    {C : Set (RelationalConfiguration L V)} {Q : Type*} (classOf : C → Q)
    (htruth : ∀ ⦃c d : C⦄, classOf c = classOf d → ∀ φ : L.Sentenceω,
      c.val ∈ modelsOf φ ↔ d.val ∈ modelsOf φ)
    (hsplit : ∀ φ : L.Sentenceω,
      (classOf '' {c : C | c.val ∈ modelsOf φ}).Countable ∨
        (classOf '' {c : C | c.val ∉ modelsOf φ}).Countable) :
    ¬ (isoSetoid L V).HasCantorAntichainOn C :=
  not_hasCantorAntichainOn_of_forall_countable_image_sentenceTheory
    (countable_image_sentenceTheory_of_splits_along classOf htruth hsplit)

/-- **Thinness from single-sentence splits along a presentation.** In a countable relational
vocabulary on a countable carrier, if `classOf : C → Q` determines `L_{ω₁ω}` truth on `C` and
every sentence has a truth side with countably many images in `Q`, then `C` is thin for
isomorphism. Neither measurability nor invariance of `C`, nor any structure or surjectivity on `Q`,
is assumed. -/
theorem isThinOn_of_splits_along [∀ n, Countable (L.Relations n)] [Countable V]
    {C : Set (RelationalConfiguration L V)} {Q : Type*} (classOf : C → Q)
    (htruth : ∀ ⦃c d : C⦄, classOf c = classOf d → ∀ φ : L.Sentenceω,
      c.val ∈ modelsOf φ ↔ d.val ∈ modelsOf φ)
    (hsplit : ∀ φ : L.Sentenceω,
      (classOf '' {c : C | c.val ∈ modelsOf φ}).Countable ∨
        (classOf '' {c : C | c.val ∉ modelsOf φ}).Countable) :
    (isoSetoid L V).IsThinOn C :=
  Setoid.isThinOn_iff_not_hasCantorAntichainOn.2
    (not_hasCantorAntichainOn_of_splits_along classOf htruth hsplit)

/-- Presentation form with an explicit truth predicate `holds : L.Sentenceω → Q → Prop`: in an
arbitrary relational vocabulary on a countable carrier, if truth on `C` is read through `holds`
along `classOf : C → Q` and each sentence holds or fails on only countably many points of `Q`, then
`C` carries no Cantor antichain for isomorphism. -/
theorem not_hasCantorAntichainOn_of_holds_splits [Countable V]
    {C : Set (RelationalConfiguration L V)} {Q : Type*}
    (classOf : C → Q) (holds : L.Sentenceω → Q → Prop)
    (hholds : ∀ (φ : L.Sentenceω) (c : C), c.val ∈ modelsOf φ ↔ holds φ (classOf c))
    (hsplit : ∀ φ : L.Sentenceω, {q : Q | holds φ q}.Countable ∨ {q : Q | ¬ holds φ q}.Countable) :
    ¬ (isoSetoid L V).HasCantorAntichainOn C := by
  refine not_hasCantorAntichainOn_of_splits_along classOf
    (fun c d hcd φ => by rw [hholds φ c, hholds φ d, hcd]) fun φ => ?_
  rcases hsplit φ with hpos | hneg
  · refine .inl (hpos.mono ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact (hholds φ c).1 hc
  · refine .inr (hneg.mono ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact mt (hholds φ c).2 hc

/-- Presentation form with an explicit truth predicate `holds : L.Sentenceω → Q → Prop`: if truth
on `C` is read through `holds` along `classOf : C → Q` and each sentence holds or fails on only
countably many points of `Q`, then `C` is thin for isomorphism. -/
theorem isThinOn_of_holds_splits [∀ n, Countable (L.Relations n)] [Countable V]
    {C : Set (RelationalConfiguration L V)} {Q : Type*}
    (classOf : C → Q) (holds : L.Sentenceω → Q → Prop)
    (hholds : ∀ (φ : L.Sentenceω) (c : C), c.val ∈ modelsOf φ ↔ holds φ (classOf c))
    (hsplit : ∀ φ : L.Sentenceω, {q : Q | holds φ q}.Countable ∨ {q : Q | ¬ holds φ q}.Countable) :
    (isoSetoid L V).IsThinOn C :=
  Setoid.isThinOn_iff_not_hasCantorAntichainOn.2
    (not_hasCantorAntichainOn_of_holds_splits classOf holds hholds hsplit)

/-- **Cantor-antichain exclusion from single-sentence isomorphism-class cuts.** On a countable
carrier in an arbitrary relational vocabulary, if for every `L_{ω₁ω}` sentence `θ` either
`C ∩ modelsOf θ` or `C \ modelsOf θ` meets only countably many isomorphism classes, then `C`
carries no Cantor antichain for isomorphism. Neither measurability nor isomorphism invariance of `C`
is required. -/
theorem not_hasCantorAntichainOn_of_sentence_splits [Countable V]
    {C : Set (RelationalConfiguration L V)}
    (hsplit : ∀ θ : L.Sentenceω,
      (Quotient.mk (isoSetoid L V) '' (C ∩ modelsOf θ)).Countable ∨
        (Quotient.mk (isoSetoid L V) '' (C \ modelsOf θ)).Countable) :
    ¬ (isoSetoid L V).HasCantorAntichainOn C := by
  refine not_hasCantorAntichainOn_of_splits_along (C.domRestrict (Quotient.mk (isoSetoid L V)))
    (fun c d hcd φ => (isomorphismInvariant_modelsOf φ).mem_iff (Quotient.exact hcd)) fun θ => ?_
  simpa only [← Set.mem_compl_iff, ← Set.preimage_ofPred_eq (f := Subtype.val), Set.ofPred_mem_eq,
    Set.image_domRestrict, Set.inter_comm _ C, ← Set.sdiff_eq] using hsplit θ

/-- **Thinness from single-sentence isomorphism-class cuts.** If for every `L_{ω₁ω}` sentence `θ`
either `C ∩ modelsOf θ` or `C \ modelsOf θ` meets only countably many isomorphism classes, then `C`
is thin for isomorphism. Neither measurability nor isomorphism invariance of `C` is required. -/
theorem isThinOn_of_sentence_splits [∀ n, Countable (L.Relations n)] [Countable V]
    {C : Set (RelationalConfiguration L V)}
    (hsplit : ∀ θ : L.Sentenceω,
      (Quotient.mk (isoSetoid L V) '' (C ∩ modelsOf θ)).Countable ∨
        (Quotient.mk (isoSetoid L V) '' (C \ modelsOf θ)).Countable) :
    (isoSetoid L V).IsThinOn C :=
  Setoid.isThinOn_iff_not_hasCantorAntichainOn.2
    (not_hasCantorAntichainOn_of_sentence_splits hsplit)

/-- **Single-sentence `φ ⊓ θ` / `φ ⊓ θ.not` cuts forbid Cantor antichains.** On a countable carrier
`V` in an arbitrary relational vocabulary, if for every `L_{ω₁ω}` sentence `θ` either `φ ⊓ θ` or
`φ ⊓ θ.not` has countably many models on `V` up to isomorphism, then `modelsOf (V := V) φ` carries
no Cantor antichain for isomorphism. -/
theorem not_hasCantorAntichainOn_modelsOf_of_countable_quotient_inf_or_not
    [Countable V] {φ : L.Sentenceω}
    (h : ∀ θ : L.Sentenceω,
      Countable (Quotient (isoSetoidOn V (φ ⊓ θ))) ∨
        Countable (Quotient (isoSetoidOn V (φ ⊓ θ.not)))) :
    ¬ (isoSetoid L V).HasCantorAntichainOn (modelsOf (V := V) φ) :=
  not_hasCantorAntichainOn_of_sentence_splits fun θ =>
    (countable_quotient_isoSetoidOn_inf_or_not_iff φ θ).1 (h θ)

/-- **Single-sentence `φ ⊓ θ` / `φ ⊓ θ.not` cuts force thinness.** On a countable carrier `V` in a
countable relational vocabulary, if for every `L_{ω₁ω}` sentence `θ` either `φ ⊓ θ` or `φ ⊓ θ.not`
has countably many models on `V` up to isomorphism, then `modelsOf (V := V) φ` is thin for
isomorphism. -/
theorem isThinOn_modelsOf_of_countable_quotient_inf_or_not
    [∀ n, Countable (L.Relations n)] [Countable V] {φ : L.Sentenceω}
    (h : ∀ θ : L.Sentenceω,
      Countable (Quotient (isoSetoidOn V (φ ⊓ θ))) ∨
        Countable (Quotient (isoSetoidOn V (φ ⊓ θ.not)))) :
    (isoSetoid L V).IsThinOn (modelsOf (V := V) φ) :=
  Setoid.isThinOn_iff_not_hasCantorAntichainOn.2
    (not_hasCantorAntichainOn_modelsOf_of_countable_quotient_inf_or_not h)

end Splits

end TauCeti.RelationalConfiguration
