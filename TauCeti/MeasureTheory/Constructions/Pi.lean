/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt

import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Coordinate projections of finite product measures

This file records measure-preserving coordinate projections and refreshes for finite product
measures.

**Projecting along an embedding.** If `e : ι ↪ κ`, restriction of a product-distributed
assignment on `κ` to the coordinates in the image of `e` has the corresponding product law on
`ι`. This is the finite-family form of the fact that a subfamily of independent coordinates is
still independent.

**Splitting off the first coordinate.** `MeasurableEquiv.piFinSuccAbove` at `0` is `Fin.cons` in
the reverse direction; composing a measurable function with `Fin.cons` is measurable on the product
of the head and the tail. Read forwards, `Fin.cons` carries the product of a measure `μ` with
the product measure `Measure.pi ν` on `Fin n → β` to the product measure `Fin.cons μ ν` on
`Fin (n + 1) → β`.

**Currying.** A product measure over the pairs `⟨i, j⟩` of a sigma type is the product over `i`
of the product measures over `j`: `MeasurableEquiv.piCurry` carries one to the other. Mathlib has
this for products of probability measures (`MeasureTheory.Measure.infinitePi_map_piCurry`); here
the factors are σ-finite. It regroups the coordinates of a product of products, for instance when
an orthonormal basis is chosen in each factor of a Euclidean product.

**Fibrewise maps.** Grouping coordinates along a finite map and applying a measure-preserving
map to each fibre gives the product of the fibre laws. In particular, sums over disjoint fibres
remain independent, so distribution-specific aggregation reduces to the law of each fibre sum.

**Reading off a pair of coordinates.** The evaluation map `x ↦ (x a, x b)` at two distinct indices
pushes `Measure.pi μ` forward to `μ a ⊗ μ b`: distinct coordinates of a product measure are
independent, and each single coordinate has law `μ a` (Mathlib's `measurePreserving_eval`). This
is the two-variable companion of `measurePreserving_eval`, and is what transports an
almost-everywhere statement about a pair back to the product space.

**Splitting off one coordinate.** `MeasurableEquiv.piSplitAt` pushes `Measure.pi μ` forward to
`μ i₀ ⊗ Measure.pi fun j : {i // i ≠ i₀} ↦ μ j`. Mathlib splits a product measure along a
predicate and leaves both halves as products over subtypes; a construction that singles out one
index wants the one-element half collapsed to the factor itself.

**Refreshing a pair of coordinates.** Overwriting two *distinct*
probability coordinates by an independent pair samples the same law: the map

`(z, s, t) ↦ Function.update (Function.update z a s) b t`

pushes `(Measure.pi μ) ⊗ (μ a ⊗ μ b)` forward to `Measure.pi μ`. The two overwritten coordinates
carry the fresh samples and the remaining coordinates keep the ones they had, which is the product
law again.

For `a = b` the pair degenerates to a single refresh because the second update overwrites the
first. The distinctness hypothesis records the two-slot factorisation needed by consumers of this
construction.

**Mixing two samples.** For independent samples `x⁰`, `x¹` of a product of probability measures
and a set of indices `s`, the point `s.piecewise x¹ x⁰` reading the coordinates in `s` from `x¹`
and the others from `x⁰` is again a sample of the product. The vertices of the box spanned by two
independent points of a product space are of this form, one for each `s`.

**Three and four coordinates.** Mathlib identifies `Fin 2 → β` with `β × β`
(`MeasurableEquiv.finTwoArrow`, `measurePreserving_finTwoArrow`). `finThreeArrow`
and `finFourArrow` are the next two cases, identifying `Fin 3 → β` and `Fin 4 → β`
with the right-nested products `β × β × β` and `β × β × β × β`; under them the product measure
`Measure.pi fun _ => μ` becomes the iterated product of `μ`. The paired version,
`finFourArrowPairPair`, groups alternate coordinates as `((x 0, x 2), (x 1, x 3))` and carries
the product measure to `(μ ⊗ μ) ⊗ (μ ⊗ μ)`.

**Nonzero products.** A finite product of nonzero σ-finite measures is nonzero, since its total
mass is the product of the nonzero total masses of the factors. Mathlib has no such `NeZero`
instance for `Measure.pi`.

**Extensionality from boxes.** A finite measure on a finite product space, which need not be a
product measure, is determined by its values on measurable boxes `Set.univ.pi s`, because boxes
form a π-system generating the product σ-algebra and contain the whole space. The same holds on
`γ × (∀ i, α i)` for the products `S ×ˢ Set.univ.pi s`. These are the box analogues of Mathlib's
`MeasureTheory.Measure.ext_prod`; Mathlib's `MeasureTheory.Measure.pi_eq` covers only the case
where one side is a product measure.

**Integrating over fibres.** Splitting the coordinates along a predicate `p` with Mathlib's
`MeasurableEquiv.piEquivPiSubtypeProd`, the product measure of a measurable set is the integral,
over the coordinates outside `p`, of the product measures of its fibres. This is the
finite-product form of `MeasureTheory.Measure.prod_apply_symm`.

**Sums and multiples of factors.** A product of finite sums of measures expands, as in
`Finset.prod_univ_sum`, into the sum of the products of one summand from each factor, and scaling
the factors by `c i` scales the product measure by `∏ i, c i`. Together they expand the `n`-fold
product of a mixture of laws into products of its components.

## Main statements

* `TauCeti.measurePreserving_pi_comp_embedding` — restricting a product assignment along an
  embedding is measure preserving;
* `MeasureTheory.Measure.measurePreserving_finCons` — prepending a coordinate with `Fin.cons` is
  measure preserving;
* `TauCeti.measurePreserving_piCurry` — currying a product measure over a sigma type is measure
  preserving;
* `TauCeti.measurePreserving_pi_fiberwise` — applying measure-preserving maps to disjoint fibres
  gives the product of their laws;
* `TauCeti.measurePreserving_eval_pair` — reading off two distinct coordinates is measure
  preserving;
* `TauCeti.measurePreserving_piSplitAt` — separating the coordinate `i₀` from the rest is
  measure preserving;
* `TauCeti.map_update_prod_pi`, `TauCeti.measurePreserving_update_prod_pi` — a one-coordinate
  refresh scales the product measure by the total mass of the refreshed factor, and so is measure
  preserving for a probability factor;
* `TauCeti.measurePreserving_update_update` — the two-coordinate refresh is measure
  preserving;
* `TauCeti.measurePreserving_piecewise` — choosing each coordinate from one of two independent
  samples of a product of probability measures is measure preserving;
* `TauCeti.finThreeArrow` and `TauCeti.finFourArrow`, with
  `TauCeti.measurePreserving_finThreeArrow` and `TauCeti.measurePreserving_finFourArrow` — functions
  on `Fin 3` and `Fin 4` as iterated products, carrying `Measure.pi` to the iterated product
  measure;
* `TauCeti.finFourArrowPairPair` and `TauCeti.measurePreserving_finFourArrowPairPair` — functions
  on `Fin 4` as two pairs of alternate coordinates, carrying `Measure.pi` to a product of two
  product measures.
* `MeasureTheory.Measure.instNeZeroPi` — a finite product of nonzero σ-finite measures is
  nonzero;
* `MeasureTheory.Measure.ext_pi` — two finite measures on a finite product that agree on
  measurable boxes are equal;
* `MeasureTheory.Measure.ext_prod_pi` — two finite measures on `γ × (∀ i, α i)` that agree
  on products of a measurable set and a measurable box are equal;
* `MeasureTheory.Measure.pi_finsetSum` — a product of finite sums of measures is the sum of the
  products of the summands;
* `MeasureTheory.Measure.pi_smul` — scaling the factors scales the product measure;
* `MeasureTheory.Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm` — the product measure
  of a set is the integral of the measures of its fibres over the coordinates satisfying a
  predicate.

## Implementation

`measurePreserving_eval_pair` reads the pair law off Mathlib's independence of the coordinates of a
product measure, `ProbabilityTheory.iIndepFun_pi`, through
`ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map`.

The proof of `measurePreserving_update_update` splits the product into the coordinates `{a, b}`
and their complement using Mathlib's measure-preserving product equivalences. The fresh pair
replaces the selected coordinates, while the complementary coordinates are projected from the
original assignment; recombining the two parts is pointwise the double update.
-/

public section

open Function MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

namespace TauCeti

open ProbabilityTheory

/-- The inverse of `MeasurableEquiv.piFinSuccAbove` at `0` on a constant family is `Fin.cons`. -/
theorem _root_.MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons {β : Type*}
    [MeasurableSpace β] {n : ℕ} (a : β) (w : Fin n → β) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => β) 0).symm (a, w) = Fin.cons a w := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]

/-- Composing a measurable function on `Fin (n + 1) → β` with `Fin.cons` is measurable on the
product of the head and the tail. -/
theorem _root_.Measurable.comp_finCons {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {n : ℕ}
    {F : (Fin (n + 1) → β) → γ} (hF : Measurable F) :
    Measurable (fun p : β × (Fin n → β) => F (Fin.cons p.1 p.2)) := by
  convert hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => β) 0).symm.measurable
    using 1
  exact funext fun p => congrArg F (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons ..).symm

/-- Restricting a finite product-distributed assignment along an embedding of index types is
measure preserving. The target product uses exactly the marginals selected by the embedding. -/
theorem measurePreserving_pi_comp_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : κ → Type*} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (μ j)] (e : ι ↪ κ) :
    MeasurePreserving (fun x : ∀ j, α j => fun i => x (e i))
      (Measure.pi μ) (Measure.pi fun i => μ (e i)) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (e i), ?_⟩
  have hindep : iIndepFun (fun i (x : ∀ j, α j) => x (e i)) (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) fun _ => aemeasurable_id).precomp e.injective
  rw [hindep.map_fun_eq_pi_map fun i => (measurable_pi_apply (e i)).aemeasurable]
  congr 1
  funext i
  exact (measurePreserving_eval μ (e i)).map_eq

/-- **Prepending a coordinate.** `Fin.cons` carries the product of a measure `μ` with the product
measure `Measure.pi ν` on `Fin n → β` to the product measure `Measure.pi (Fin.cons μ ν)` on
`Fin (n + 1) → β`, whose first factor is `μ` and whose other factors are the `ν i`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_finCons {β : Type*} [MeasurableSpace β]
    {n : ℕ} (μ : Measure β) (ν : Fin n → Measure β) [SigmaFinite μ] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun p : β × (Fin n → β) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → β))
      (μ.prod (Measure.pi ν)) (Measure.pi (Fin.cons μ ν)) := by
  have (i : Fin (n + 1)) : SigmaFinite ((Fin.cons μ ν : Fin (n + 1) → Measure β) i) := by
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> infer_instance
  have h := (measurePreserving_piFinSuccAbove (Fin.cons μ ν : Fin (n + 1) → Measure β) 0).symm
  simp only [Fin.cons_zero, Fin.succAbove_zero, Fin.cons_succ] at h
  convert h using 1
  exact funext fun p ↦ (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2).symm

/-- **Currying a finite product measure.** A product measure indexed by the pairs `⟨i, j⟩` with
`j : κ i` is carried by `MeasurableEquiv.piCurry` to the product over `i` of the product measures
over `j`.

Mathlib's `MeasureTheory.Measure.infinitePi_map_piCurry` is the corresponding statement for
products of probability measures; here the factors are only σ-finite. -/
theorem measurePreserving_piCurry {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)]
    {X : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi fun p : (i : ι) × κ i => μ p.1 p.2) (Measure.pi fun i => Measure.pi (μ i)) := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.piCurry X).symm.measurable,
    (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : Sigma.uncurry ⁻¹' univ.pi s = univ.pi fun i => univ.pi fun j => s ⟨i, j⟩ := by
    simpa using uncurry_preimage_sigma_pi univ (fun _ => univ) s
  rw [MeasurableEquiv.map_apply, MeasurableEquiv.coe_piCurry_symm, hpre, Measure.pi_pi,
    ← Finset.univ_sigma_univ, Finset.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Currying a finite product indexed by pairs preserves the product measure for arbitrary
sigma-finite coordinate measures. -/
theorem measurePreserving_curry {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → κ → Measure α) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α)
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2) (Measure.pi fun i ↦ Measure.pi (μ i)) := by
  convert (measurePreserving_piCurry μ).comp
    ((measurePreserving_piCongrLeft
      (fun p : ι × κ ↦ μ p.1 p.2) (Equiv.sigmaEquivProd ι κ)).symm) using 1
  ext z i j
  simp only [MeasurableEquiv.coe_curry, MeasurableEquiv.coe_piCurry, Function.comp_apply,
    Function.curry, Sigma.curry]
  exact (Equiv.piCongrLeft_symm_apply (fun _ : ι × κ ↦ α)
    (Equiv.sigmaEquivProd ι κ) z ⟨i, j⟩).symm

/-- Applying a measure-preserving map to each fibre of a finite coordinate map gives the product
of the fibre laws. The coordinate measures and the fibre laws need only be σ-finite. -/
theorem measurePreserving_pi_fiberwise {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {α : ι → Type*} {β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]
    (f : ι → κ) (μ : ∀ i, Measure (α i)) (ν : ∀ j, Measure (β j))
    [∀ i, SigmaFinite (μ i)] [∀ j, SigmaFinite (ν j)]
    {g : ∀ j, (∀ i : {i // f i = j}, α i) → β j}
    (hg : ∀ j, MeasurePreserving (g j) (Measure.pi fun i : {i // f i = j} => μ i) (ν j)) :
    MeasurePreserving (fun x j => g j (fun i => x i)) (Measure.pi μ) (Measure.pi ν) := by
  -- Reindex the coordinates by their fibres, then curry the product.
  have h₁ : MeasurePreserving
      (fun (x : ∀ i, α i) (p : (j : κ) × {i // f i = j}) => x p.2)
      (Measure.pi μ) (Measure.pi fun p : (j : κ) × {i // f i = j} => μ p.2) := by
    have h := (measurePreserving_piCongrLeft μ (Equiv.sigmaFiberEquiv f)).symm
      (MeasurableEquiv.piCongrLeft α (Equiv.sigmaFiberEquiv f))
    have hfun : ⇑(MeasurableEquiv.piCongrLeft α (Equiv.sigmaFiberEquiv f)).symm =
        fun (x : ∀ i, α i) (p : (j : κ) × {i // f i = j}) => x p.2 := by
      funext x p
      exact Equiv.piCongrLeft_symm_apply α (Equiv.sigmaFiberEquiv f) x p
    rw [hfun] at h
    exact h
  exact ((measurePreserving_pi _ _ hg).comp
    (measurePreserving_piCurry fun (j : κ) (i : {i // f i = j}) => μ i)).comp h₁

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

omit [DecidableEq ι] in
/-- **Two distinct coordinates of a product measure carry the product of their laws.** Reading off
the coordinates `a ≠ b` of a product-distributed assignment pushes `Measure.pi μ` forward to
`μ a ⊗ μ b`.

The one-coordinate statement is Mathlib's `MeasureTheory.measurePreserving_eval`; distinctness is
what makes the pair independent, and hence its law a product. -/
theorem measurePreserving_eval_pair (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {a b : ι} (hab : a ≠ b) :
    MeasurePreserving (fun x : ∀ i, α i => (x a, x b)) (Measure.pi μ) ((μ a).prod (μ b)) := by
  refine ⟨(measurable_pi_apply a).prodMk (measurable_pi_apply b), ?_⟩
  have hindep : (fun x : ∀ i, α i => x a) ⟂ᵢ[Measure.pi μ] fun x : ∀ i, α i => x b :=
    (iIndepFun_pi (X := fun i => (id : α i → α i)) fun _ => aemeasurable_id).indepFun hab
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (measurable_pi_apply b).aemeasurable] at hindep
  rw [hindep, (measurePreserving_eval μ a).map_eq, (measurePreserving_eval μ b).map_eq]

/-- **Splitting off one coordinate of a finite product measure.** `MeasurableEquiv.piSplitAt`,
which reads a product-distributed assignment as its value at `i₀` paired with its values at the
remaining indices, pushes `Measure.pi μ` forward to
`μ i₀ ⊗ Measure.pi fun j : {i // i ≠ i₀} => μ j`.

This is Mathlib's `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` for the predicate
`(· = i₀)`, with the one-element factor collapsed to `μ i₀`. -/
theorem measurePreserving_piSplitAt (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i₀ : ι) :
    MeasurePreserving (MeasurableEquiv.piSplitAt i₀ α)
      (Measure.pi μ) ((μ i₀).prod (Measure.pi fun j : {i // i ≠ i₀} => μ j)) := by
  let _ : Unique {i : ι // i = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun x => Subtype.ext x.property⟩
  let _ : Fintype {i : ι // i = i₀} := Subtype.fintype _
  have hfun :
      Prod.map (MeasurableEquiv.piUnique fun i : {i : ι // i = i₀} => α i) id ∘
        MeasurableEquiv.piEquivPiSubtypeProd α (· = i₀) =
      ⇑(MeasurableEquiv.piSplitAt i₀ α) := by
    funext x
    rw [MeasurableEquiv.piSplitAt_apply]
    -- The singleton factor evaluates at its default element `⟨i₀, rfl⟩`.
    rfl
  rw [← hfun]
  exact ((measurePreserving_piUnique fun i : {i : ι // i = i₀} => μ i).prod
    (MeasurePreserving.id (Measure.pi fun j : {i : ι // i ≠ i₀} => μ j))).comp
    (measurePreserving_piEquivPiSubtypeProd μ (· = i₀))

/-- **Resampling one coordinate.** Overwriting the `i`-th coordinate of a product sample by an
independent draw from `μ i` pushes `Measure.pi μ ⊗ μ i` forward to `μ i univ • Measure.pi μ`: the
discarded old coordinate contributes its total mass, which may be infinite. -/
theorem map_update_prod_pi (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) :
    Measure.map (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) = μ i Set.univ • Measure.pi μ := by
  -- The refresh splits off the old coordinate, discards it and inserts the new one.
  let e := MeasurableEquiv.piSplitAt i α
  have hsplit := measurePreserving_piSplitAt μ i
  have hfun : (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2) =
      e.symm ∘ Prod.swap ∘ Prod.map Prod.snd id ∘ Prod.map e id := by
    ext1 ⟨x, b⟩
    conv_lhs => rw [← e.symm_apply_apply x]
    exact MeasurableEquiv.update_piSplitAt_symm i (e x) b
  have hdrop : MeasurePreserving (Prod.snd : α i × (∀ j : {j // j ≠ i}, α j) → _)
      ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j))
      (μ i Set.univ • Measure.pi fun j : {j // j ≠ i} => μ j) :=
    ⟨measurable_snd, Measure.map_snd_prod⟩
  rw [hfun, ← Measure.map_map e.symm.measurable (by fun_prop),
    ← Measure.map_map measurable_swap (by fun_prop),
    ← Measure.map_map (measurable_snd.prodMap measurable_id) (e.measurable.prodMap measurable_id),
    (hsplit.prod (MeasurePreserving.id (μ i))).map_eq,
    (hdrop.prod (MeasurePreserving.id (μ i))).map_eq, Measure.prod_smul_left, Measure.map_smul,
    Measure.prod_swap, Measure.map_smul, (MeasurePreserving.symm e hsplit).map_eq]
  exacts [e.symm.measurable.aemeasurable, measurable_swap.aemeasurable]

/-- Resampling one probability coordinate of a product sample from an independent draw of that
coordinate's law preserves the product measure. -/
theorem measurePreserving_update_prod_pi (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
  ⟨measurable_update', by rw [map_update_prod_pi, measure_univ, one_smul]⟩

/-- Overwriting the two distinct coordinates `a` and `b` of a product-distributed assignment by an
independent pair leaves the product law unchanged. -/
theorem measurePreserving_update_update (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {a b : ι} [IsProbabilityMeasure (μ a)]
    [IsProbabilityMeasure (μ b)] (hab : a ≠ b) :
    MeasurePreserving
      (fun w : (∀ i, α i) × α a × α b => update (update w.1 a w.2.1) b w.2.2)
      ((Measure.pi μ).prod ((μ a).prod (μ b))) (Measure.pi μ) := by
  let s : Finset ι := {a}
  let t : Finset ι := {b}
  have hdis : Disjoint s t := Finset.disjoint_singleton.2 hab
  let p : ι → Prop := fun i => i ∈ s ∪ t
  let splitEquiv := MeasurableEquiv.piEquivPiSubtypeProd α p
  let singleA := (MeasurableEquiv.piUnique fun i : s => α i).symm
  let singleB := (MeasurableEquiv.piUnique fun i : t => α i).symm
  have hsplit := measurePreserving_piEquivPiSubtypeProd μ p
  have hsingleA : MeasurePreserving singleA (μ a) (Measure.pi fun i : s => μ i) := by
    simpa [singleA, s] using MeasurePreserving.symm
      (MeasurableEquiv.piUnique fun i : s => α i)
      (measurePreserving_piUnique fun i : s => μ i)
  have hsingleB : MeasurePreserving singleB (μ b) (Measure.pi fun i : t => μ i) := by
    simpa [singleB, t] using MeasurePreserving.symm
      (MeasurableEquiv.piUnique fun i : t => α i)
      (measurePreserving_piUnique fun i : t => μ i)
  have hselected := (measurePreserving_piFinsetUnion hdis μ).comp (hsingleA.prod hsingleB)
  have hpi : (@Measure.pi (Subtype p) (fun i => α i)
      (Finset.Subtype.fintype (s ∪ t)) (fun i => inferInstance) fun i => μ i) =
      @Measure.pi (Subtype p) (fun i => α i) (Subtype.fintype p)
        (fun i => inferInstance) fun i => μ i := by
    congr 1
    exact Subsingleton.elim _ _
  let _ : IsProbabilityMeasure (@Measure.pi (Subtype p) (fun i => α i) (Subtype.fintype p)
      (fun i => inferInstance) fun i => μ i) := by
    rw [← hpi, ← hselected.map_eq]
    infer_instance
  have hrest := measurePreserving_snd.comp hsplit
  have hcombine := (hselected.prod hrest).comp
    (Measure.measurePreserving_swap (μ := Measure.pi μ) (ν := (μ a).prod (μ b)))
  have hcombine' : MeasurePreserving
      (Prod.map ((MeasurableEquiv.piFinsetUnion α hdis) ∘ Prod.map singleA singleB)
        (Prod.snd ∘ MeasurableEquiv.piEquivPiSubtypeProd α p) ∘ Prod.swap)
      ((Measure.pi μ).prod ((μ a).prod (μ b)))
      ((@Measure.pi (Subtype p) (fun i => α i) (Subtype.fintype p)
          (fun i => inferInstance) fun i => μ i).prod
        (Measure.pi fun i : {i // ¬p i} => μ i)) := by
    refine ⟨hcombine.measurable, ?_⟩
    exact hcombine.map_eq.trans
      (congrArg (fun m => m.prod (Measure.pi fun i : {i // ¬p i} => μ i)) hpi)
  have hrefresh := (MeasurePreserving.symm splitEquiv hsplit).comp hcombine'
  refine hrefresh.congr (by fun_prop) (ae_of_all _ fun w => ?_)
  -- `MeasurePreserving.comp` stores the composite function definitionally, so the pointwise
  -- statement of the helper applies as it stands.
  change splitEquiv.symm
      (MeasurableEquiv.piFinsetUnion α hdis (singleA w.2.1, singleB w.2.2),
        (splitEquiv w.1).2) = update (update w.1 a w.2.1) b w.2.2
  rw [Function.update_eq_updateFinset, Function.update_eq_updateFinset,
    Function.updateFinset_updateFinset hdis]
  exact Finset.measurableEquiv_piEquivPiSubtypeProd_symm_apply_eq_updateFinset (s ∪ t) w.1
    (Equiv.piFinsetUnion α hdis (singleA w.2.1, singleB w.2.2))

omit [DecidableEq ι] in
/-- **Choosing each coordinate from one of two independent samples.** If `x⁰` and `x¹` are
independent samples of a finite product of probability measures, the point `s.piecewise x¹ x⁰`,
with the coordinates of `x¹` on `s` and those of `x⁰` off `s`, is again a sample of the product:
each of its coordinates is a coordinate of `x⁰` or of `x¹`, and distinct coordinates stay
independent. -/
theorem measurePreserving_piecewise (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Set ι) [DecidablePred (· ∈ s)] :
    MeasurePreserving (fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ s <;> simp only [piecewise, hi, ↓reduceIte] <;> fun_prop
  refine ⟨hm, (Measure.pi_eq fun A hA => ?_).symm⟩
  -- A box pulls back to the product of the boxes cut out by `A` on `sᶜ` and on `s`.
  have hpre : (fun x : (∀ i, α i) × (∀ i, α i) => s.piecewise x.2 x.1) ⁻¹' univ.pi A =
      univ.pi (fun i => if i ∈ s then univ else A i) ×ˢ
        univ.pi (fun i => if i ∈ s then A i else univ) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_prod, piecewise]
    rw [← forall_and]
    exact forall_congr' fun i => by by_cases hi : i ∈ s <;> simp [hi]
  rw [Measure.map_apply hm (.univ_pi hA), hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [hi]

section FinArrow

variable {β : Type*} [MeasurableSpace β]

/-- Functions on `Fin 3` are triples, reading off the three coordinates. Mathlib has the
two-coordinate version, `MeasurableEquiv.finTwoArrow`. -/
def finThreeArrow : (Fin 3 → β) ≃ᵐ β × β × β :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => β) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl β) MeasurableEquiv.finTwoArrow)

/-- `finThreeArrow` reads off the three coordinates. -/
@[simp]
theorem finThreeArrow_apply (x : Fin 3 → β) :
    finThreeArrow x = (x 0, x 1, x 2) := (rfl)

/-- The inverse of `finThreeArrow` sends a triple to the corresponding vector. -/
@[simp]
theorem finThreeArrow_symm_apply (p : β × β × β) :
    finThreeArrow.symm p = ![p.1, p.2.1, p.2.2] :=
  finThreeArrow.symm_apply_eq.2 (by simp)

/-- Under `finThreeArrow` the product measure on `Fin 3 → β` is the iterated
product `μ ⊗ (μ ⊗ μ)`. -/
theorem measurePreserving_finThreeArrow (μ : Measure β) [SigmaFinite μ] :
    MeasurePreserving (finThreeArrow (β := β)) (Measure.pi fun _ : Fin 3 => μ)
      (μ.prod (μ.prod μ)) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0)

/-- Functions on `Fin 4` are quadruples, reading off the four coordinates. -/
def finFourArrow : (Fin 4 → β) ≃ᵐ β × β × β × β :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => β) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl β) finThreeArrow)

/-- `finFourArrow` reads off the four coordinates. -/
@[simp]
theorem finFourArrow_apply (x : Fin 4 → β) :
    finFourArrow x = (x 0, x 1, x 2, x 3) := (rfl)

/-- The inverse of `finFourArrow` sends a quadruple to the corresponding
vector. -/
@[simp]
theorem finFourArrow_symm_apply (p : β × β × β × β) :
    finFourArrow.symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2] :=
  finFourArrow.symm_apply_eq.2 (by simp)

/-- Under `finFourArrow` the product measure on `Fin 4 → β` is the iterated
product `μ ⊗ (μ ⊗ (μ ⊗ μ))`. -/
theorem measurePreserving_finFourArrow (μ : Measure β) [SigmaFinite μ] :
    MeasurePreserving (finFourArrow (β := β)) (Measure.pi fun _ : Fin 4 => μ)
      (μ.prod (μ.prod (μ.prod μ))) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_finThreeArrow μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) 0)

/-- Functions on `Fin 4` are two pairs of alternate coordinates. -/
def finFourArrowPairPair : (Fin 4 → β) ≃ᵐ (β × β) × (β × β) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => β) (Equiv.swap 1 2)).trans
    finFourArrow).trans MeasurableEquiv.prodAssoc.symm

/-- `finFourArrowPairPair` groups the zeroth and second coordinates, then the first and third. -/
@[simp]
theorem finFourArrowPairPair_apply (x : Fin 4 → β) :
    finFourArrowPairPair x = ((x 0, x 2), (x 1, x 3)) := by
  simp [finFourArrowPairPair, finFourArrow_apply, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, Equiv.swap_apply_def]

/-- The inverse of `finFourArrowPairPair` interleaves the two pairs. -/
@[simp]
theorem finFourArrowPairPair_symm_apply (p : (β × β) × (β × β)) :
    finFourArrowPairPair.symm p = ![p.1.1, p.2.1, p.1.2, p.2.2] :=
  finFourArrowPairPair.symm_apply_eq.2 (by simp)

/-- Under `finFourArrowPairPair` the product measure on `Fin 4 → β` is
`(μ ⊗ μ) ⊗ (μ ⊗ μ)`. -/
theorem measurePreserving_finFourArrowPairPair (μ : Measure β) [SigmaFinite μ] :
    MeasurePreserving (finFourArrowPairPair (β := β)) (Measure.pi fun _ : Fin 4 => μ)
      ((μ.prod μ).prod (μ.prod μ)) :=
  (measurePreserving_prodAssoc μ μ (μ.prod μ)).symm.comp
    ((measurePreserving_finFourArrow μ).comp
      (measurePreserving_piCongrLeft (fun _ : Fin 4 => μ) (Equiv.swap 1 2)))

end FinArrow

end TauCeti

namespace MeasureTheory.Measure

/-- A finite product of nonzero σ-finite measures is nonzero: its total mass is the product of the
total masses of the factors, none of which vanishes. -/
instance instNeZeroPi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, NeZero (μ i)] :
    NeZero (Measure.pi μ) :=
  ⟨measure_univ_ne_zero.1 <| by simp [pi_univ, Finset.prod_ne_zero_iff, NeZero.ne]⟩

variable {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Finite measures on a finite product are determined by boxes.** Two measures on
`∀ i, α i` agreeing on every measurable box `Set.univ.pi s` are equal, provided the first is finite;
the box `Set.univ` then makes the second finite too. -/
theorem ext_pi {μ ν : Measure (∀ i, α i)} [IsFiniteMeasure μ]
    (h : ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) → μ (univ.pi s) = ν (univ.pi s)) :
    μ = ν := by
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact h s fun i ↦ hs i (mem_univ i)
  · simpa using h (fun _ ↦ univ) fun _ ↦ .univ

/-- **Finite measures on `γ × (∀ i, α i)` are determined by box rectangles.** Two measures agreeing
on every product `S ×ˢ Set.univ.pi s` of a measurable set and a measurable box are equal, provided
the first is finite. -/
theorem ext_prod_pi {γ : Type*} [MeasurableSpace γ] {μ ν : Measure (γ × ∀ i, α i)}
    [IsFiniteMeasure μ]
    (h : ∀ S : Set γ, MeasurableSet S → ∀ s : ∀ i, Set (α i), (∀ i, MeasurableSet (s i)) →
      μ (S ×ˢ univ.pi s) = ν (S ×ˢ univ.pi s)) :
    μ = ν := by
  refine ext_of_generate_finite (image2 (· ×ˢ ·) {S : Set γ | MeasurableSet S}
    (univ.pi '' univ.pi fun i ↦ {s : Set (α i) | MeasurableSet s})) ?_ ?_ ?_ ?_
  · exact (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)).symm
  · exact MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi
  · rintro _ ⟨S, hS, _, ⟨s, hs, rfl⟩, rfl⟩
    exact h S hS s fun i ↦ hs i (mem_univ i)
  · simpa using h univ .univ (fun _ ↦ univ) fun _ ↦ .univ

/-- **Expanding a product of finite sums of measures.** The product of the finite sums
`∑ j ∈ t i, μ i j` is the sum, over the choices `x ∈ Fintype.piFinset t` of one summand in each
coordinate, of the product measures `Measure.pi fun i ↦ μ i (x i)`. This is the measure form of
`Finset.prod_univ_sum`. -/
theorem pi_finsetSum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {κ : ι → Type*} (t : ∀ i, Finset (κ i))
    (μ : ∀ i, κ i → Measure (α i)) [∀ i j, SigmaFinite (μ i j)] :
    Measure.pi (fun i ↦ ∑ j ∈ t i, μ i j) =
      ∑ x ∈ Fintype.piFinset t, Measure.pi fun i ↦ μ i (x i) := by
  have (i : ι) : SigmaFinite (∑ j ∈ t i, μ i j) :=
    Finset.sum_induction _ SigmaFinite (fun _ _ _ _ ↦ inferInstance) inferInstance
      fun _ _ ↦ inferInstance
  refine pi_eq fun s _ ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, pi_pi, Finset.prod_univ_sum]

/-- **Scaling the factors of a product measure.** Multiplying each factor of a finite product
measure by a scalar `c i` multiplies the product measure by `∏ i, c i`. -/
theorem pi_smul {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (c : ι → ℝ≥0) (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  refine pi_eq fun s _ ↦ ?_
  simp only [pi_pi, coe_nnreal_smul_apply, Finset.prod_mul_distrib, ENNReal.ofNNReal_finsetProd]

/-- **Fibres over a set of coordinates.** The measure of a set under a finite product measure is
the integral, over the coordinates outside `p`, of the product measures of its fibres over the
coordinates in `p`. This is `MeasureTheory.Measure.prod_apply_symm` transported along Mathlib's
splitting `MeasurableEquiv.piEquivPiSubtypeProd` of the coordinates. -/
theorem pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] {s : Set (∀ i, α i)} (hs : MeasurableSet s) :
    Measure.pi μ s = ∫⁻ z, Measure.pi (fun i : {i // p i} ↦ μ i)
      {y | (MeasurableEquiv.piEquivPiSubtypeProd α p).symm (y, z) ∈ s}
        ∂Measure.pi fun i : {i // ¬p i} ↦ μ i := by
  rw [← (measurePreserving_piEquivPiSubtypeProd μ p).symm.measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply_symm ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurable hs)]
  rfl

end MeasureTheory.Measure

namespace MeasureTheory

variable {n : ℕ} {α : Fin (n + 2) → Type*} [∀ k, MeasurableSpace (α k)]

/-- Splitting off a pair preserves the finite product of coordinatewise sigma-finite measures. -/
theorem measurePreserving_piFinPair (μ : ∀ k, Measure (α k)) [∀ k, SigmaFinite (μ k)]
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinPair (α := α) i j) (Measure.pi μ)
      (((μ i).prod (μ (i.succAbove j))).prod
        (Measure.pi fun l ↦ μ (i.succAbove (j.succAbove l)))) := by
  have h := ((measurePreserving_prodAssoc (μ i) (μ (i.succAbove j))
        (Measure.pi fun l ↦ μ (i.succAbove (j.succAbove l)))).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id (μ i)).prod
        (measurePreserving_piFinSuccAbove (fun k ↦ μ (i.succAbove k)) j)).comp
      (measurePreserving_piFinSuccAbove μ i))
  refine h.congr (MeasurableEquiv.piFinPair i j).measurable (Filter.Eventually.of_forall ?_)
  intro z
  rw [MeasurableEquiv.piFinPair_apply]
  rfl

end MeasureTheory
