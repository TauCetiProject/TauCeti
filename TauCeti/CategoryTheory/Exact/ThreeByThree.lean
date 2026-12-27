/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Basic
public import TauCeti.CategoryTheory.Exact.Bicartesian
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The `3 × 3` lemma for exact categories

A commutative `3 × 3` diagram in an additive category is recorded as a short complex of short
complexes `D : ShortComplex (ShortComplex C)`. Its three objects `D.X₁`, `D.X₂`, `D.X₃` are the
top, middle and bottom rows, and its two morphisms `D.f`, `D.g` are maps of rows; the three
columns are `D.map ShortComplex.π₁`, `D.map ShortComplex.π₂` and `D.map ShortComplex.π₃`.
Every row and every column therefore has zero composite.

This file proves the `3 × 3` lemma for the conflations of an exact structure `E`, intrinsically,
using only Quillen's axioms and no ambient abelian category. Suppose that all three columns are
conflations.

* If the middle row is a conflation, then the top row is a conflation exactly when the bottom
  row is.
* If the top and bottom rows are conflations, then so is the middle row.

The second statement needs the middle row to have zero composite; in the formalization this is
part of the data of the short complex `D.X₂`. Applied to the transposed diagram, it shows that if
all three rows and the two outer columns are conflations, then so is the middle column.

In an abelian category the file also constructs such diagrams: two short exact sequences with the
same middle term are the middle row and the middle column of a `3 × 3` diagram all of whose rows and
columns are short exact. Its corners are the subquotients in the Zassenhaus comparison of two
filtrations of length two.

## Implementation notes

Both statements of the `3 × 3` lemma for exact categories are reduced to the cokernel `Q` of the
composite inflation from the top left corner to the centre of the diagram, using the Noether
conflations through `Q` with `Q` prescribed in advance
(`TauCeti.ExactStructure.exists_conflation_of_conflation_comp`). The bottom row is then obtained by
exchanging two quotients of `Q`, and the middle row as a base change of the bottom row along a
bicartesian square, followed by the converse of the Noether conflation. The statement for the top
row follows from the one for the bottom row in the opposite exact category.

The proofs read the columns of a `3 × 3` diagram through two families of `rfl` lemmas. The
column `D.map ShortComplex.πᵢ` is the short complex `ShortComplex.mk D.f.τᵢ D.g.τᵢ _`
(`CategoryTheory.ShortComplex.map_π₁_eq` and its siblings). In the opposite diagram
`ShortComplex.mk (ShortComplex.opMap D.g) (ShortComplex.opMap D.f)`, the rows are `D.X₃.op`,
`D.X₂.op`, `D.X₁.op`, and its `i`-th column is `(D.map ShortComplex.π₄₋ᵢ).op`
(`CategoryTheory.ShortComplex.opMap_map_π₁` and its siblings).

## Main results

* `TauCeti.ExactStructure.conflation_of_conflation_comp`: a map whose composite with an
  inflation is an inflation, with induced map on cokernels an inflation, is itself an inflation
  with the expected cokernel.
* `TauCeti.ExactStructure.exists_conflation_comp_of_conflation`: exchanging the quotients of an
  object by two admissible subobjects, `(Q/A')/A ≅ (Q/A)/A'`.
* `TauCeti.ExactStructure.conflation_X₃_of_conflation_X₁` and
  `TauCeti.ExactStructure.conflation_X₁_of_conflation_X₃`: either outer row of a `3 × 3` diagram
  with conflation columns and middle row forces the other one.
* `TauCeti.ExactStructure.conflation_X₁_iff_conflation_X₃`: the two previous statements together.
* `TauCeti.ExactStructure.conflation_X₂_of_conflation_X₁_of_conflation_X₃`: conflation columns
  and outer rows force the middle row to be a conflation.
* `TauCeti.ExactStructure.conflation_map_π₂_of_conflation_map_π₁_of_conflation_map_π₃`:
  conflation rows and outer columns force the middle column to be a conflation.
* `CategoryTheory.ShortComplex.ShortExact.exists_shortExact_of_shortExact`: in an abelian category,
  two short exact sequences with the same middle term cross in a `3 × 3` diagram.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>. Corollary 3.6 is the `3 × 3` lemma. As there, the proofs
  rest on the Noether isomorphism (Lemma 3.5) and on bicartesian squares (Proposition 2.12).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)

/-- **The converse of the Noether conflation.** Let `X ⟶ Y ⟶ Z` be a conflation with maps `i`,
`p`, let `j : Y ⟶ W` be such that `i ≫ j` is an inflation with cokernel `c : W ⟶ Q`, and let
`α : Z ⟶ Q` be the induced map on cokernels. If `α` is an inflation with cokernel `β : Q ⟶ V`,
then `j` is an inflation with cokernel `c ≫ β`. -/
theorem conflation_of_conflation_comp {X Y Z W Q V : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    {hip : i ≫ p = 0} (h₁ : E.Conflation (ShortComplex.mk i p hip)) {j : Y ⟶ W} {c : W ⟶ Q}
    {hc : (i ≫ j) ≫ c = 0} (h₂ : E.Conflation (ShortComplex.mk (i ≫ j) c hc)) {α : Z ⟶ Q}
    {β : Q ⟶ V} {hαβ : α ≫ β = 0} (h₃ : E.Conflation (ShortComplex.mk α β hαβ))
    (hα : j ≫ c = p ≫ α) :
    E.Conflation (ShortComplex.mk j (c ≫ β) (by rw [reassoc_of% hα, hαβ, comp_zero])) := by
  -- The kernel `K` of the composite deflation `c ≫ β` receives `j`; comparing the conflations
  -- `X ⟶ Y ⟶ Z` and `X ⟶ K ⟶ Z` by the short five lemma shows that `Y ≅ K`.
  obtain ⟨K, k, r, s, hk, hsr, hK, hS, hkr, hsk⟩ := E.exists_conflation_comp' h₃ h₂
  have hpairK := E.isKernelCokernelPair _ hK
  have : Mono k := hpairK.mono_f
  have : Mono α := (E.isKernelCokernelPair _ h₃).mono_f
  have hj : j ≫ c ≫ β = 0 := by rw [reassoc_of% hα, hαβ, comp_zero]
  obtain ⟨m, hm⟩ : ∃ m : Y ⟶ K, m ≫ k = j := ⟨_, hpairK.lift_f j hj⟩
  let φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk s r hsr :=
    { τ₁ := 𝟙 X
      τ₂ := m
      τ₃ := 𝟙 Z
      comm₁₂ := by
        rw [← cancel_mono k]
        simp [hm, hsk]
      comm₂₃ := by
        rw [← cancel_mono α]
        simp [← hkr, reassoc_of% hm, hα] }
  have : IsIso m := E.isIso₂_of_conflation_of_isIso₁₃ φ h₁ hS
  exact E.conflation_of_iso (S := ShortComplex.mk k (c ≫ β) hk)
    (ShortComplex.isoMk (asIso m).symm (Iso.refl _) (Iso.refl _) (by simp [← hm]) (by simp)) hK

/-- **Exchanging two quotients.** Let `A ⟶ Q ⟶ U` and `A' ⟶ Q ⟶ B` be conflations, with maps
`a`, `b` and `a'`, `b'`, and suppose that the composite `a' ≫ b : A' ⟶ U` is an inflation with
cokernel `p : U ⟶ V`. Then `a ≫ b' : A ⟶ B` is an inflation, and its cokernel is `V`, through a map
`q : B ⟶ V` with `b' ≫ q = b ≫ p`. In the classical notation, `(Q/A')/A ≅ (Q/A)/A'`. -/
theorem exists_conflation_comp_of_conflation {A A' B U V Q : C} {a : A ⟶ Q} {b : Q ⟶ U}
    {hab : a ≫ b = 0} (h₁ : E.Conflation (ShortComplex.mk a b hab)) {a' : A' ⟶ Q} {b' : Q ⟶ B}
    {hab' : a' ≫ b' = 0} (h₂ : E.Conflation (ShortComplex.mk a' b' hab')) {p : U ⟶ V}
    {hp : (a' ≫ b) ≫ p = 0} (h₃ : E.Conflation (ShortComplex.mk (a' ≫ b) p hp)) :
    ∃ (q : B ⟶ V) (hq : (a ≫ b') ≫ q = 0),
      E.Conflation (ShortComplex.mk (a ≫ b') q hq) ∧ b' ≫ q = b ≫ p := by
  -- The kernel `K` of `b ≫ p : Q ⟶ V` is an extension of `A'` by `A`, split by `a'`.
  obtain ⟨K, k, r, s, hk, hsr, hK, hS, hkr, hsk⟩ := E.exists_conflation_comp' h₃ h₁
  have hpairK := E.isKernelCokernelPair _ hK
  have : Mono (a' ≫ b) := (E.isKernelCokernelPair _ h₃).mono_f
  obtain ⟨σ, hσ⟩ : ∃ σ : A' ⟶ K, σ ≫ k = a' :=
    ⟨_, hpairK.lift_f a' (by rw [← Category.assoc]; exact hp)⟩
  have hσr : σ ≫ r = 𝟙 _ := by
    rw [← cancel_mono (a' ≫ b)]
    simp [← hkr, reassoc_of% hσ]
  subst hσ
  obtain ⟨ρ, hsρ, hσρ, hid⟩ : ∃ ρ : K ⟶ A, s ≫ ρ = 𝟙 _ ∧ σ ≫ ρ = 0 ∧
      ρ ≫ s + r ≫ σ = 𝟙 _ := by
    let spl := (E.isKernelCokernelPair _ hS).splittingOfSection σ hσr
    have hs : spl.s = σ := IsKernelCokernelPair.splittingOfSection_s _ _ _
    refine ⟨spl.r, spl.f_r, ?_, ?_⟩
    · rw [← hs]
      exact spl.s_r
    · rw [← hs]
      exact spl.id
  have hsplit : E.Conflation (ShortComplex.mk σ ρ hσρ) :=
    E.conflation_of_splitting
      { r := r
        s := s
        f_r := hσr
        s_g := hsρ
        id := by rw [add_comm]; exact hid }
  -- Dividing `K ⟶ Q ⟶ V` by `A'` gives the required conflation.
  obtain ⟨α, β, hαβ, hT, hα, hβ⟩ := E.exists_conflation_of_conflation_comp hsplit hK h₂
  have hα' : α = a ≫ b' := by
    simp [← hsk, hα, reassoc_of% hsρ]
  subst hα'
  exact ⟨β, hαβ, hT, hβ⟩

variable {E}

/-- The common setup of the `3 × 3` lemma. In a `3 × 3` diagram whose middle column and top row
are conflations, let `c : B ⟶ Q` be a cokernel of the composite inflation from the top left corner
to the centre, through either of its two factorisations. Then the Noether conflation
`C' ⟶ Q ⟶ B''` exists, and the map `β₁ : Q ⟶ C` induced by the middle row is compatible with the
right column and the bottom row. -/
private theorem exists_threeByThree_cokernel {D : ShortComplex (ShortComplex C)}
    (h₂ : E.Conflation (D.map ShortComplex.π₂)) (hX₁ : E.Conflation D.X₁) :
    ∃ (Q : C) (c : D.X₂.X₂ ⟶ Q) (hc : (D.f.τ₁ ≫ D.X₂.f) ≫ c = 0)
      (hc' : (D.X₁.f ≫ D.f.τ₂) ≫ c = 0) (α₂ : D.X₁.X₃ ⟶ Q) (β₂ : Q ⟶ D.X₃.X₂)
      (hαβ₂ : α₂ ≫ β₂ = 0) (β₁ : Q ⟶ D.X₂.X₃),
      E.Conflation (ShortComplex.mk (D.f.τ₁ ≫ D.X₂.f) c hc) ∧
      E.Conflation (ShortComplex.mk (D.X₁.f ≫ D.f.τ₂) c hc') ∧
      E.Conflation (ShortComplex.mk α₂ β₂ hαβ₂) ∧ c ≫ β₂ = D.g.τ₂ ∧ c ≫ β₁ = D.X₂.g ∧
      α₂ ≫ β₁ = D.f.τ₃ ∧ β₂ ≫ D.X₃.g = β₁ ≫ D.g.τ₃ := by
  rw [ShortComplex.map_π₂_eq] at h₂
  have : Epi D.X₁.g := (E.isKernelCokernelPair _ hX₁).epi_g
  obtain ⟨Q, c, hc', hQ'⟩ := (ConflationClass.isInflation_iff _ (D.X₁.f ≫ D.f.τ₂)).1
    (E.isInflation_comp D.X₁.f D.f.τ₂ (E.isInflation_f hX₁) (E.isInflation_f h₂))
  have hpairQ := E.isKernelCokernelPair _ hQ'
  have : Epi c := hpairQ.epi_g
  have hc : (D.f.τ₁ ≫ D.X₂.f) ≫ c = 0 := by rw [D.f.comm₁₂]; exact hc'
  have hQ : E.Conflation (ShortComplex.mk (D.f.τ₁ ≫ D.X₂.f) c hc) :=
    E.conflation_mk_of_eq hQ' D.f.comm₁₂.symm rfl
  obtain ⟨α₂, β₂, hαβ₂, hII, hα₂, hβ₂⟩ := E.exists_conflation_of_conflation_comp hX₁ h₂ hQ'
  have hz : (D.X₁.f ≫ D.f.τ₂) ≫ D.X₂.g = 0 := by
    simp [← D.f.comm₁₂]
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : Q ⟶ D.X₂.X₃, c ≫ β₁ = D.X₂.g := ⟨_, hpairQ.g_desc D.X₂.g hz⟩
  refine ⟨Q, c, hc, hc', α₂, β₂, hαβ₂, β₁, hQ, hQ', hII, hβ₂, hβ₁, ?_, ?_⟩
  · rw [← cancel_epi D.X₁.g]
    simp [← reassoc_of% hα₂, hβ₁, D.f.comm₂₃]
  · rw [← cancel_epi c]
    simp [reassoc_of% hβ₂, reassoc_of% hβ₁, D.g.comm₂₃]

/-- **The `3 × 3` lemma, top to bottom.** In a `3 × 3` diagram whose three columns and middle
row are conflations, if the top row is a conflation then so is the bottom row. -/
theorem conflation_X₃_of_conflation_X₁ {D : ShortComplex (ShortComplex C)}
    (h₁ : E.Conflation (D.map ShortComplex.π₁)) (h₂ : E.Conflation (D.map ShortComplex.π₂))
    (h₃ : E.Conflation (D.map ShortComplex.π₃)) (hX₁ : E.Conflation D.X₁)
    (hX₂ : E.Conflation D.X₂) : E.Conflation D.X₃ := by
  rw [ShortComplex.map_π₁_eq] at h₁
  rw [ShortComplex.map_π₃_eq] at h₃
  have : Epi D.g.τ₁ := (E.isKernelCokernelPair _ h₁).epi_g
  -- The two Noether conflations `A'' ⟶ Q ⟶ C` and `C' ⟶ Q ⟶ B''` through the cokernel `Q` of the
  -- composite inflation from the top left corner to the centre.
  obtain ⟨Q, c, hc, -, α₂, β₂, hαβ₂, β₁, hQ, -, hII, hβ₂, hβ₁, e₁, e₃⟩ :=
    exists_threeByThree_cokernel h₂ hX₁
  have : Epi c := (E.isKernelCokernelPair _ hQ).epi_g
  have : Epi β₂ := (E.isKernelCokernelPair _ hII).epi_g
  obtain ⟨α₁, β₁', hαβ₁, hI, hα₁, hβ₁'⟩ := E.exists_conflation_of_conflation_comp h₁ hX₂ hQ
  obtain rfl : β₁ = β₁' := by rw [← cancel_epi c, hβ₁, hβ₁']
  have e₂ : α₁ ≫ β₂ = D.X₃.f := by
    rw [← cancel_epi D.g.τ₁]
    simp [← reassoc_of% hα₁, hβ₂, D.g.comm₁₂]
  -- The third column is `C' ⟶ Q ⟶ C ⟶ C''`; exchanging the quotients of `Q` by `A''` and by `C'`
  -- gives the bottom row.
  have h₃' : E.Conflation (ShortComplex.mk (α₂ ≫ β₁) D.g.τ₃
      (by simp [e₁, ← ShortComplex.comp_τ₃])) :=
    E.conflation_mk_of_eq h₃ e₁.symm rfl
  obtain ⟨q, hq₀, hT, hq⟩ := E.exists_conflation_comp_of_conflation hI hII h₃'
  exact E.conflation_mk_of_eq hT e₂ (by rw [← cancel_epi β₂, hq, e₃])

/-- **The `3 × 3` lemma, bottom to top.** In a `3 × 3` diagram whose three columns and middle
row are conflations, if the bottom row is a conflation then so is the top row. -/
theorem conflation_X₁_of_conflation_X₃ {D : ShortComplex (ShortComplex C)}
    (h₁ : E.Conflation (D.map ShortComplex.π₁)) (h₂ : E.Conflation (D.map ShortComplex.π₂))
    (h₃ : E.Conflation (D.map ShortComplex.π₃)) (hX₃ : E.Conflation D.X₃)
    (hX₂ : E.Conflation D.X₂) : E.Conflation D.X₁ := by
  -- The opposite diagram has rows `D.X₃.op`, `D.X₂.op`, `D.X₁.op` and the opposite columns in
  -- reverse order.
  have z₁ : D.f.τ₁ ≫ D.g.τ₁ = 0 := by simp [← ShortComplex.comp_τ₁]
  have z₂ : D.f.τ₂ ≫ D.g.τ₂ = 0 := by simp [← ShortComplex.comp_τ₂]
  have z₃ : D.f.τ₃ ≫ D.g.τ₃ = 0 := by simp [← ShortComplex.comp_τ₃]
  have w : ShortComplex.opMap D.g ≫ ShortComplex.opMap D.f = 0 := by
    ext <;> simp [z₁, z₂, z₃]
  have h₁' := (E.op_conflation_op_iff _).2 h₃
  have h₂' := (E.op_conflation_op_iff _).2 h₂
  have h₃' := (E.op_conflation_op_iff _).2 h₁
  rw [← ShortComplex.opMap_map_π₁ D w] at h₁'
  rw [← ShortComplex.opMap_map_π₂ D w] at h₂'
  rw [← ShortComplex.opMap_map_π₃ D w] at h₃'
  exact (E.op_conflation_op_iff D.X₁).1 <| conflation_X₃_of_conflation_X₁ h₁' h₂' h₃'
    ((E.op_conflation_op_iff _).2 hX₃) ((E.op_conflation_op_iff _).2 hX₂)

/-- **The `3 × 3` lemma for the outer rows.** In a `3 × 3` diagram whose three columns and middle
row are conflations, the top row is a conflation exactly when the bottom row is. -/
theorem conflation_X₁_iff_conflation_X₃ {D : ShortComplex (ShortComplex C)}
    (h₁ : E.Conflation (D.map ShortComplex.π₁)) (h₂ : E.Conflation (D.map ShortComplex.π₂))
    (h₃ : E.Conflation (D.map ShortComplex.π₃)) (hX₂ : E.Conflation D.X₂) :
    E.Conflation D.X₁ ↔ E.Conflation D.X₃ :=
  ⟨fun hX₁ => conflation_X₃_of_conflation_X₁ h₁ h₂ h₃ hX₁ hX₂,
    fun hX₃ => conflation_X₁_of_conflation_X₃ h₁ h₂ h₃ hX₃ hX₂⟩

/-- **The `3 × 3` lemma for the middle row.** In a `3 × 3` diagram whose three columns and outer
rows are conflations, the middle row is a conflation. The middle row has zero composite because
it is a short complex; this hypothesis does not follow from commutativity of the diagram. -/
theorem conflation_X₂_of_conflation_X₁_of_conflation_X₃ {D : ShortComplex (ShortComplex C)}
    (h₁ : E.Conflation (D.map ShortComplex.π₁)) (h₂ : E.Conflation (D.map ShortComplex.π₂))
    (h₃ : E.Conflation (D.map ShortComplex.π₃)) (hX₁ : E.Conflation D.X₁)
    (hX₃ : E.Conflation D.X₃) : E.Conflation D.X₂ := by
  rw [ShortComplex.map_π₁_eq] at h₁
  have hpair₁ := E.isKernelCokernelPair _ h₁
  have : Epi D.g.τ₁ := hpair₁.epi_g
  -- The Noether conflation `C' ⟶ Q ⟶ B''` through the cokernel `Q` of the composite inflation
  -- from the top left corner to the centre, and the maps `A'' ⟶ Q ⟶ C` induced by the middle row.
  obtain ⟨Q, c, hc, -, α₂, β₂, hαβ₂, β₁, hQ, -, hII, hβ₂, hβ₁, e₁, e₃⟩ :=
    exists_threeByThree_cokernel h₂ hX₁
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : D.X₃.X₁ ⟶ Q, D.g.τ₁ ≫ α₁ = D.X₂.f ≫ c :=
    ⟨_, hpair₁.g_desc (D.X₂.f ≫ c) (by rw [← Category.assoc]; exact hc)⟩
  have e₂ : α₁ ≫ β₂ = D.X₃.f := by
    rw [← cancel_epi D.g.τ₁]
    simp [reassoc_of% hα₁, hβ₂, D.g.comm₁₂]
  have e₄ : α₁ ≫ β₁ = 0 := by
    rw [← cancel_epi D.g.τ₁]
    simp [reassoc_of% hα₁, hβ₁]
  -- The square `Q ⟶ C`, `Q ⟶ B''`, `C ⟶ C''`, `B'' ⟶ C''` is a pullback, so `A'' ⟶ Q ⟶ C` is the
  -- base change of the bottom row along `C ⟶ C''`.
  let φ : ShortComplex.mk α₂ β₂ hαβ₂ ⟶ D.map ShortComplex.π₃ :=
    { τ₁ := 𝟙 _
      τ₂ := β₁
      τ₃ := D.X₃.g
      comm₁₂ := by simp [e₁]
      comm₂₃ := by simp [e₃] }
  have sq : IsPullback β₁ β₂ D.g.τ₃ D.X₃.g := E.isPullback_of_conflation_of_isIso₁ φ hII h₃
  have hB := E.conflation_baseChange hX₃ sq.flip
  rw [baseChange_def] at hB
  have hα₁' : α₁ = baseChangeι D.X₃ sq.flip :=
    sq.flip.hom_ext (by rw [baseChangeι_fst, e₂]) (by rw [baseChangeι_snd, e₄])
  subst hα₁'
  exact E.conflation_mk_of_eq (E.conflation_of_conflation_comp h₁ hQ hB hα₁.symm) rfl hβ₁

/-- **The `3 × 3` lemma for the middle column.** In a `3 × 3` diagram whose three rows and outer
columns are conflations, the middle column is a conflation. This is the middle-row statement for
the transposed diagram. -/
theorem conflation_map_π₂_of_conflation_map_π₁_of_conflation_map_π₃
    {D : ShortComplex (ShortComplex C)} (hX₁ : E.Conflation D.X₁) (hX₂ : E.Conflation D.X₂)
    (hX₃ : E.Conflation D.X₃) (h₁ : E.Conflation (D.map ShortComplex.π₁))
    (h₃ : E.Conflation (D.map ShortComplex.π₃)) : E.Conflation (D.map ShortComplex.π₂) := by
  -- The transposed diagram `T`, whose maps of rows are the maps of the rows of `D`. The rows of
  -- `T` are the columns of `D`, and the columns of `T` are the rows of `D` up to the
  -- eta-expansion `ShortComplex.map_π₁_eq`.
  let T : ShortComplex (ShortComplex C) :=
    .mk (ShortComplex.homMk (S₁ := D.map ShortComplex.π₁) (S₂ := D.map ShortComplex.π₂)
        D.X₁.f D.X₂.f D.X₃.f D.f.comm₁₂.symm D.g.comm₁₂.symm)
      (ShortComplex.homMk (S₂ := D.map ShortComplex.π₃) D.X₁.g D.X₂.g D.X₃.g
        D.f.comm₂₃.symm D.g.comm₂₃.symm)
      (by ext <;> simp)
  exact conflation_X₂_of_conflation_X₁_of_conflation_X₃ (D := T) hX₁ hX₂ hX₃ h₁ h₃

end ExactStructure

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- **Two short exact sequences with the same middle term cross in a `3 × 3` diagram.** Let
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence `S` in an abelian category, and let
`0 ⟶ K ⟶ X₂ ⟶ Q ⟶ 0` be another one through its middle term. Then `S` is the middle row of a
`3 × 3` diagram with short exact rows and columns whose middle column is the second sequence: the
top row `S₁` is `0 ⟶ K ∩ X₁ ⟶ K ⟶ K / (K ∩ X₁) ⟶ 0`, and the bottom row `S₃` is the quotient. -/
theorem ShortExact.exists_shortExact_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    {K Q : C} {i : K ⟶ S.X₂} {p : S.X₂ ⟶ Q} {w : i ≫ p = 0}
    (h : (ShortComplex.mk i p w).ShortExact) :
    ∃ (S₁ S₃ : ShortComplex C) (φ : S₁ ⟶ S) (ψ : S ⟶ S₃) (hφψ : φ ≫ ψ = 0) (e₁ : S₁.X₂ ≅ K)
      (e₃ : S₃.X₂ ≅ Q), S₁.ShortExact ∧ S₃.ShortExact ∧ (ShortComplex.mk φ ψ hφψ).ShortExact ∧
        (ShortComplex.mk φ.τ₁ ψ.τ₁ (by rw [← comp_τ₁, hφψ, zero_τ₁])).ShortExact ∧
        (ShortComplex.mk φ.τ₃ ψ.τ₃ (by rw [← comp_τ₃, hφψ, zero_τ₃])).ShortExact ∧
        φ.τ₂ = e₁.hom ≫ i ∧ ψ.τ₂ ≫ e₃.hom = p := by
  have := hS.mono_f
  have : Mono i := h.mono_f
  let S₁ := ShortComplex.mk _ _ (comp_factorThruImage_eq_zero (kernel.condition (i ≫ S.g)))
  have hS₁ : S₁.ShortExact := (exact_kernel (i ≫ S.g)).shortExact_factorThruImage
  have hk : (kernel.ι (i ≫ S.g) ≫ i) ≫ S.g = 0 := by simp
  let φ : S₁ ⟶ S :=
    { τ₁ := hS.exact.lift _ hk
      τ₂ := i
      τ₃ := image.ι (i ≫ S.g)
      comm₁₂ := hS.exact.lift_f _ hk
      comm₂₃ := (image.fac (i ≫ S.g)).symm }
  have : Mono φ.τ₃ := inferInstanceAs (Mono (image.ι _))
  have : Mono φ.τ₁ := by
    have := hS₁.mono_f
    have : Mono (φ.τ₁ ≫ S.f) := by rw [φ.comm₁₂]; infer_instance
    exact mono_of_mono _ S.f
  have : Mono φ := ⟨fun a b h ↦ hom_ext _ _
    ((cancel_mono φ.τ₁).1 congr(($h).τ₁)) ((cancel_mono i).1 congr(($h).τ₂))
    ((cancel_mono φ.τ₃).1 congr(($h).τ₃))⟩
  have := hS₁.epi_g
  -- The bottom row is the cokernel of `φ`; its middle term is the cokernel `Q` of `i`.
  have hφ := TauCeti.cokernelSequence_shortExact φ
  have hc₁ := hφ.map_of_exact π₁
  have hc₂ := hφ.map_of_exact π₂
  have hc₃ := hφ.map_of_exact π₃
  rw [map_π₁_eq] at hc₁
  rw [map_π₂_eq] at hc₂
  rw [map_π₃_eq] at hc₃
  -- The middle component of `φ` is `i` by definition.
  have hφ₂ : IsColimit (CokernelCofork.ofπ (f := i) (cokernel.π φ).τ₂
    (congrArg Hom.τ₂ (cokernel.condition φ))) := hc₂.gIsCokernel
  exact ⟨S₁, cokernel φ, φ, cokernel.π φ, cokernel.condition φ, Iso.refl _,
    hφ₂.coconePointUniqueUpToIso h.gIsCokernel, hS₁,
    hS.of_isColimit_cokernelCofork hS₁.exact φ _ (cokernel.condition φ) (cokernelIsCokernel φ),
    hφ, hc₁, hc₃, (Category.id_comp i).symm,
    hφ₂.comp_coconePointUniqueUpToIso_hom h.gIsCokernel .one⟩

end CategoryTheory.ShortComplex
