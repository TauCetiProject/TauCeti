/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.FieldTheory.RealClosure.Hom
import Mathlib.Basic.Finite.Sum
import TauCeti.Algebra.MvPolynomial.IntegerModel
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Transfer

/-!
# Extension of semialgebraic sets

`RingHom.semialgebraicExtension` extends a set along a coefficient map by taking the union
of the realizations of all its finite polynomial sign descriptions. For a strictly increasing
map the trace on the original points recovers every semialgebraic set. In particular this
holds for maps from an ordered real closed field to a nontrivial ordered ring.

Over general rings even a description of the empty set may acquire solutions. For example,
the equation `x² = 2` acquires solutions along the inclusion of the rationals into the reals.
`RingHom.semialgebraicExtension_setOf_sign_eval_eq_union` isolates the exact obstruction to
using any one description. Its realization together with the extension of the empty set
gives the entire extension. Thus extension preserves intersections and unions of semialgebraic
sets even before proving that unsolvable systems remain unsolvable.

Along a homomorphism from an ordered real closed field to an ordered field, unsolvable systems
do remain unsolvable, by the transfer of polynomial systems `TauCeti.exists_sign_eval_map_iff`.
So the extension of the empty set is empty, and the extension of a set is described by any one
of its descriptions, with mapped coefficients. It follows that extension commutes with
complements, with inverse images under polynomial maps and with composition of homomorphisms, and
takes finite sets to their images. When the target is also real closed, extension commutes with
existential quantification over any block of coordinates, so with the projection forgetting one
coordinate; the proof eliminates that coordinate uniformly in all ordered real closed fields
(`TauCeti.isUniformlySemialgebraic_exists_sign_aeval_sumElim`), with the coefficients of the
description as parameters.

## Main results

* `RingHom.semialgebraicExtension_setOf_sign_eval`: **independence of the description**.
* `RingHom.isSemialgebraic_semialgebraicExtension`: every extension is semialgebraic.
* `RingHom.semialgebraicExtension_compl`, `RingHom.semialgebraicExtension_inter`,
  `RingHom.semialgebraicExtension_union`: extension commutes with Boolean operations.
* `RingHom.preimage_semialgebraicExtension`: the trace of the extension is the original set.
* `RingHom.semialgebraicExtension_comp`: extension along a composite of homomorphisms.
* `RingHom.semialgebraicExtension_eq_image_of_finite`: the extension of a finite set is its image.
* `RingHom.semialgebraicExtension_preimage_eval`, `RingHom.semialgebraicExtension_preimage_comp`:
  extension commutes with inverse images under polynomial maps and under maps of coordinates.
* `RingHom.eq_of_sumElim_mem_semialgebraicExtension`: the extension of a relation
  that relates every point to at most one point has the same property.
* `RingHom.semialgebraicExtension_setOf_exists_sumElim`: extension commutes with existential
  quantification over a block of coordinates.
* `RingHom.semialgebraicExtension_image_tail`: extension commutes with the projection forgetting
  the coordinate `0`.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Propositions 5.1.1, 5.1.3–5.1.4, Definition 5.1.2, Remark 5.1.5 and Proposition 5.2.1,
  pp. 97–99.
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §2.5.3, Propositions 2.87–2.88 and Exercise 2.16, pp. 72–73.

The proof of `RingHom.semialgebraicExtension_setOf_exists_sumElim` follows
`TauCeti.isSemialgebraic_image_tail_of_isRealClosed`, adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, `POLY/Semialgebraic/Projection.lean`.
-/

public section

namespace RingHom

open TauCeti MvPolynomial SignType Set

universe u v

variable {σ : Type*} {R : Type u} {S : Type v}

section CommRing

variable [CommRing R] [LinearOrder R] [CommRing S] [LinearOrder S]
  (f : R →+* S) {s t : Set (σ → R)} {y : σ → S}

/-- Extend a set by mapping coefficients in all finite sign descriptions of it.
A set with no such description has empty extension. -/
def semialgebraicExtension (s : Set (σ → R)) : Set (σ → S) :=
  {y | ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
    s = {x | Φ fun i => sign (eval x (p i))} ∧ Φ fun i => sign (eval y ((p i).map f))}

/-- The extension as a set of points satisfying a mapped sign description. -/
theorem semialgebraicExtension_def (s : Set (σ → R)) :
    f.semialgebraicExtension s =
      {y | ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
        s = {x | Φ fun i => sign (eval x (p i))} ∧ Φ fun i => sign (eval y ((p i).map f))} :=
  (rfl)

/-- Membership is witnessed by a sign description that holds at the new point. -/
theorem mem_semialgebraicExtension_iff :
    y ∈ f.semialgebraicExtension s ↔
      ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
        s = {x | Φ fun i => sign (eval x (p i))} ∧ Φ fun i => sign (eval y ((p i).map f)) := by
  rw [f.semialgebraicExtension_def, Set.mem_ofPred_eq]

/-- To witness membership one may use any finite index type for the polynomials. -/
theorem mem_semialgebraicExtension_of_sign_eval {ι : Type*} [_root_.Finite ι]
    (p : ι → MvPolynomial σ R) (Φ : (ι → SignType) → Prop)
    (hs : s = {x | Φ fun i => sign (eval x (p i))})
    (hy : Φ fun i => sign (eval y ((p i).map f))) :
    y ∈ f.semialgebraicExtension s := by
  obtain ⟨m, ⟨e⟩⟩ := _root_.Finite.exists_equiv_fin ι
  refine f.mem_semialgebraicExtension_iff.mpr ⟨m, p ∘ e.symm, fun v => Φ (v ∘ e), ?_, ?_⟩
  · simpa [Function.comp_def] using hs
  · simpa [Function.comp_def] using hy

/-- A nonsemialgebraic set has no sign description to extend. -/
theorem semialgebraicExtension_eq_empty_of_not_isSemialgebraic (hs : ¬ IsSemialgebraic s) :
    f.semialgebraicExtension s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨_, p, Φ, rfl, _⟩ := f.mem_semialgebraicExtension_iff.mp hy
  exact hs (isSemialgebraic_setOf_sign_eval p Φ)

/-- A set whose extension has a point is semialgebraic. -/
theorem isSemialgebraic_of_mem_semialgebraicExtension (hy : y ∈ f.semialgebraicExtension s) :
    IsSemialgebraic s := by
  by_contra hs
  rw [f.semialgebraicExtension_eq_empty_of_not_isSemialgebraic hs] at hy
  exact hy

/-- The points missed by a particular description but present in the extension satisfy
some mapped sign condition with no solution in the source. Conversely, all solutions of
such conditions belong to every semialgebraic set's extension. -/
theorem semialgebraicExtension_setOf_sign_eval_eq_union {ι : Type*} [_root_.Finite ι]
    (p : ι → MvPolynomial σ R) (Φ : (ι → SignType) → Prop) :
    f.semialgebraicExtension {x | Φ fun i => sign (eval x (p i))} =
      {y | Φ fun i => sign (eval y ((p i).map f))} ∪ f.semialgebraicExtension ∅ := by
  ext y
  constructor
  · intro hy
    by_cases h : Φ fun i => sign (eval y ((p i).map f))
    · exact Or.inl h
    obtain ⟨_, q, Ψ, he, hq⟩ := f.mem_semialgebraicExtension_iff.mp hy
    refine Or.inr (f.mem_semialgebraicExtension_of_sign_eval (Sum.elim p q)
      (fun v => ¬ Φ (v ∘ Sum.inl) ∧ Ψ (v ∘ Sum.inr)) ?_ ⟨h, hq⟩)
    -- Reduce Sum.elim on each injection to expose the intersection for compl_inter_self.
    change ∅ = {x | Φ fun i => sign (eval x (p i))}ᶜ ∩ {x | Ψ fun i => sign (eval x (q i))}
    rw [← he, Set.compl_inter_self]
  · rintro (hy | hy)
    · exact f.mem_semialgebraicExtension_of_sign_eval p Φ rfl hy
    obtain ⟨_, q, Ψ, he, hq⟩ := f.mem_semialgebraicExtension_iff.mp hy
    refine f.mem_semialgebraicExtension_of_sign_eval (Sum.elim p q)
      (fun v => Φ (v ∘ Sum.inl) ∨ Ψ (v ∘ Sum.inr)) ?_ (Or.inr hq)
    -- Reducing Sum.elim exposes the two original sign sets so he can rewrite the second.
    change _ = {x | Φ fun i => sign (eval x (p i))} ∪ {x | Ψ fun i => sign (eval x (q i))}
    rw [← he, Set.union_empty]

/-- Extension preserves intersections of semialgebraic sets. -/
@[simp]
theorem semialgebraicExtension_inter (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    f.semialgebraicExtension (s ∩ t) =
      f.semialgebraicExtension s ∩ f.semialgebraicExtension t := by
  obtain ⟨_, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  obtain ⟨_, q, Ψ, rfl⟩ := ht.exists_eq_setOf_sign_eval
  rw [f.semialgebraicExtension_setOf_sign_eval_eq_union p Φ,
    f.semialgebraicExtension_setOf_sign_eval_eq_union q Ψ, ← inter_union_distrib_right]
  exact f.semialgebraicExtension_setOf_sign_eval_eq_union (Sum.elim p q)
    (fun v => Φ (v ∘ Sum.inl) ∧ Ψ (v ∘ Sum.inr))

/-- Extension preserves unions of semialgebraic sets. -/
@[simp]
theorem semialgebraicExtension_union (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    f.semialgebraicExtension (s ∪ t) =
      f.semialgebraicExtension s ∪ f.semialgebraicExtension t := by
  obtain ⟨_, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  obtain ⟨_, q, Ψ, rfl⟩ := ht.exists_eq_setOf_sign_eval
  rw [f.semialgebraicExtension_setOf_sign_eval_eq_union p Φ,
    f.semialgebraicExtension_setOf_sign_eval_eq_union q Ψ, ← Set.union_union_distrib_right]
  exact f.semialgebraicExtension_setOf_sign_eval_eq_union (Sum.elim p q)
    (fun v => Φ (v ∘ Sum.inl) ∨ Ψ (v ∘ Sum.inr))

/-- Extension preserves inclusion whenever the larger set is semialgebraic. -/
theorem semialgebraicExtension_mono (ht : IsSemialgebraic t) (h : s ⊆ t) :
    f.semialgebraicExtension s ⊆ f.semialgebraicExtension t := by
  by_cases hs : IsSemialgebraic s
  · rw [← Set.inter_eq_left.mpr h, f.semialgebraicExtension_inter hs ht]
    exact inter_subset_right
  · rw [f.semialgebraicExtension_eq_empty_of_not_isSemialgebraic hs]
    exact empty_subset _

/-- The trace along a strictly increasing coefficient map recovers the original
semialgebraic set. -/
theorem preimage_semialgebraicExtension_of_strictMono (hf : StrictMono f)
    (hs : IsSemialgebraic s) :
    (fun x : σ → R => f ∘ x) ⁻¹' f.semialgebraicExtension s = s := by
  ext x
  rw [mem_preimage, f.mem_semialgebraicExtension_iff]
  simp only [← MvPolynomial.map_eval, hf.sign_comp]
  constructor
  · rintro ⟨_, _, _, rfl, hx⟩
    exact hx
  · obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
    exact fun hx => ⟨m, p, Φ, rfl, hx⟩

/-- Extension along a strictly increasing coefficient map preserves and reflects inclusion
of semialgebraic sets. -/
theorem semialgebraicExtension_subset_iff_of_strictMono (hf : StrictMono f)
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    f.semialgebraicExtension s ⊆ f.semialgebraicExtension t ↔ s ⊆ t := by
  constructor
  · intro h
    simpa only [f.preimage_semialgebraicExtension_of_strictMono hf hs,
      f.preimage_semialgebraicExtension_of_strictMono hf ht]
      using preimage_mono (f := fun x : σ → R => f ∘ x) h
  · exact f.semialgebraicExtension_mono ht

end CommRing

section OrderedRing

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [CommRing S] [LinearOrder S] [IsOrderedRing S] [Nontrivial S]
  (f : R →+* S) {s t : Set (σ → R)}

/-- **Trace of extension** (Bochnak–Coste–Roy, Remark 5.1.5). Over a real closed field
the points of a semialgebraic set are exactly those mapping into its extension. -/
@[simp]
theorem preimage_semialgebraicExtension (hs : IsSemialgebraic s) :
    (fun x : σ → R => f ∘ x) ⁻¹' f.semialgebraicExtension s = s :=
  f.preimage_semialgebraicExtension_of_strictMono f.strictMono_of_isRealClosed hs

/-- The image under `f` of a point of `R ^ σ` lies in the extension of a semialgebraic set if and
only if the point lies in the set. -/
@[simp]
theorem comp_mem_semialgebraicExtension_iff (hs : IsSemialgebraic s) {x : σ → R} :
    f ∘ x ∈ f.semialgebraicExtension s ↔ x ∈ s :=
  Set.ext_iff.mp (f.preimage_semialgebraicExtension hs) x

/-- Extension from a real closed field preserves and reflects inclusion of semialgebraic sets
(Bochnak–Coste–Roy, Proposition 5.1.4). -/
@[simp]
theorem semialgebraicExtension_subset_semialgebraicExtension_iff
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    f.semialgebraicExtension s ⊆ f.semialgebraicExtension t ↔ s ⊆ t :=
  f.semialgebraicExtension_subset_iff_of_strictMono f.strictMono_of_isRealClosed hs ht

end OrderedRing

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S] (f : R →+* S) {s : Set (σ → R)}

/-- Along a homomorphism from an ordered real closed field to an ordered field the extension of
the empty set is empty: a sign condition without solutions in `R` has none in `S`. -/
@[simp]
theorem semialgebraicExtension_empty : f.semialgebraicExtension (∅ : Set (σ → R)) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  obtain ⟨_, p, Φ, he, hy⟩ := f.mem_semialgebraicExtension_iff.mp hy
  obtain ⟨x, hx⟩ := (exists_sign_eval_map_iff f p Φ).mp ⟨y, hy⟩
  have hx' : x ∈ {x | Φ fun i => sign (eval x (p i))} := by rwa [mem_ofPred_eq]
  rw [← he] at hx'
  exact hx'

/-- **Independence of the description** (Bochnak–Coste–Roy, Proposition 5.1.1; Basu–Pollack–Roy,
Proposition 2.87). Along a homomorphism from an ordered real closed field to an ordered field, the
extension of the set described by a sign condition is described by the same sign condition with
mapped coefficients. -/
theorem semialgebraicExtension_setOf_sign_eval {ι : Type*} [_root_.Finite ι]
    (p : ι → MvPolynomial σ R) (Φ : (ι → SignType) → Prop) :
    f.semialgebraicExtension {x | Φ fun i => sign (eval x (p i))} =
      {y | Φ fun i => sign (eval y ((p i).map f))} := by
  rw [f.semialgebraicExtension_setOf_sign_eval_eq_union p Φ, semialgebraicExtension_empty,
    union_empty]

/-- The extension of every set along a homomorphism from an ordered real closed field to an
ordered field is semialgebraic. -/
@[simp]
theorem isSemialgebraic_semialgebraicExtension (s : Set (σ → R)) :
    IsSemialgebraic (f.semialgebraicExtension s) := by
  by_cases hs : IsSemialgebraic s
  · obtain ⟨_, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
    rw [f.semialgebraicExtension_setOf_sign_eval p Φ]
    exact isSemialgebraic_setOf_sign_eval _ Φ
  · rw [f.semialgebraicExtension_eq_empty_of_not_isSemialgebraic hs]
    exact isSemialgebraic_empty

/-- Extension commutes with complements of semialgebraic sets (Bochnak–Coste–Roy,
Proposition 5.1.3). -/
@[simp]
theorem semialgebraicExtension_compl (hs : IsSemialgebraic s) :
    f.semialgebraicExtension sᶜ = (f.semialgebraicExtension s)ᶜ := by
  obtain ⟨_, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  rw [f.semialgebraicExtension_setOf_sign_eval p Φ, compl_ofPred, compl_ofPred]
  exact f.semialgebraicExtension_setOf_sign_eval p fun ε => ¬ Φ ε

/-- The extension of the whole space is the whole space. -/
@[simp]
theorem semialgebraicExtension_univ : f.semialgebraicExtension (univ : Set (σ → R)) = univ := by
  simpa using f.semialgebraicExtension_compl (isSemialgebraic_empty (σ := σ))

/-- Extension commutes with inverse images under polynomial maps: the extension of the inverse
image of a semialgebraic set is the inverse image of its extension under the polynomial map with
mapped coefficients. -/
theorem semialgebraicExtension_preimage_eval {τ : Type*} (p : σ → MvPolynomial τ R)
    (hs : IsSemialgebraic s) :
    f.semialgebraicExtension ((fun x i ↦ eval x (p i)) ⁻¹' s) =
      (fun y i ↦ eval y ((p i).map f)) ⁻¹' f.semialgebraicExtension s := by
  obtain ⟨_, q, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  -- The value of `q i` at the point with coordinates `p` is the value of `aeval p (q i)`.
  simp only [f.semialgebraicExtension_setOf_sign_eval, preimage_ofPred_eq]
  simp only [← aeval_eq_eval, ← comp_aeval_apply]
  simp only [aeval_eq_eval, f.semialgebraicExtension_setOf_sign_eval, map_aeval_eq_aeval_map_map]

/-- Extension commutes with inverse images under a map of coordinates, such as a renaming of the
coordinates or the addition of dummy coordinates. -/
theorem semialgebraicExtension_preimage_comp {τ : Type*} (g : σ → τ) (hs : IsSemialgebraic s) :
    f.semialgebraicExtension ((fun x : τ → R ↦ x ∘ g) ⁻¹' s) =
      (fun y : τ → S ↦ y ∘ g) ⁻¹' f.semialgebraicExtension s := by
  simpa [Function.comp_def] using f.semialgebraicExtension_preimage_eval (fun i ↦ X (g i)) hs

/-- If a relation `s` between points of `R ^ σ` and points of `R ^ τ` relates every point to at
most one point, then so does its extension. -/
theorem eq_of_sumElim_mem_semialgebraicExtension {τ : Type*} {s : Set (σ ⊕ τ → R)}
    (h : ∀ x y y', Sum.elim x y ∈ s → Sum.elim x y' ∈ s → y = y') {x : σ → S} {y y' : τ → S}
    (hy : Sum.elim x y ∈ f.semialgebraicExtension s)
    (hy' : Sum.elim x y' ∈ f.semialgebraicExtension s) : y = y' := by
  have hs := f.isSemialgebraic_of_mem_semialgebraicExtension hy
  ext j
  -- Over `R` the coordinates `j` of the two values agree on the set of all `(x, y, y')` with
  -- `(x, y)` and `(x, y')` in `s`; this inclusion of semialgebraic sets extends to `S`.
  let a : σ ⊕ τ → σ ⊕ (τ ⊕ τ) := Sum.map _root_.id Sum.inl
  let b : σ ⊕ τ → σ ⊕ (τ ⊕ τ) := Sum.map _root_.id Sum.inr
  let p : Unit → MvPolynomial (σ ⊕ (τ ⊕ τ)) R := fun _ ↦ X (.inr (.inl j)) - X (.inr (.inr j))
  let Φ : (Unit → SignType) → Prop := fun ε ↦ ε () = 0
  have hsub : (fun z ↦ z ∘ a) ⁻¹' s ∩ (fun z ↦ z ∘ b) ⁻¹' s ⊆
      {z | Φ fun i ↦ sign (eval z (p i))} := by
    rintro z ⟨h₁, h₂⟩
    obtain ⟨x, y, y', rfl⟩ : ∃ x y y', Sum.elim x (Sum.elim y y') = z :=
      ⟨_, _, _, by rw [Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]⟩
    have := h x y y' (by simpa [a, Sum.elim_comp_map] using h₁)
      (by simpa [b, Sum.elim_comp_map] using h₂)
    simp [p, Φ, this]
  have := f.semialgebraicExtension_mono (isSemialgebraic_setOf_sign_eval p Φ) hsub
  rw [f.semialgebraicExtension_inter (hs.preimage_comp a) (hs.preimage_comp b),
    f.semialgebraicExtension_preimage_comp a hs, f.semialgebraicExtension_preimage_comp b hs,
    f.semialgebraicExtension_setOf_sign_eval p Φ] at this
  have hz := @this (Sum.elim x (Sum.elim y y'))
    ⟨by simpa [a, Sum.elim_comp_map] using hy, by simpa [b, Sum.elim_comp_map] using hy'⟩
  simpa [p, Φ, sub_eq_zero] using hz

/-- In finitely many coordinates, the extension of a point is its image. -/
@[simp]
theorem semialgebraicExtension_singleton [_root_.Finite σ] (a : σ → R) :
    f.semialgebraicExtension {a} = {f ∘ a} := by
  have ha : ({a} : Set (σ → R)) = {x | ∀ i, sign (eval x (X i - C (a i))) = 0} := by
    ext x
    simp [funext_iff, sub_eq_zero]
  rw [ha, f.semialgebraicExtension_setOf_sign_eval (fun i => X i - C (a i)) fun ε => ∀ i, ε i = 0]
  ext y
  simp [funext_iff, sub_eq_zero]

/-- In finitely many coordinates, the extension of a finite set is its image (Basu–Pollack–Roy,
Exercise 2.16). -/
theorem semialgebraicExtension_eq_image_of_finite [_root_.Finite σ] (hs : s.Finite) :
    f.semialgebraicExtension s = (fun x : σ → R => f ∘ x) '' s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [semialgebraicExtension_empty, image_empty]
  | @insert a s _ hs ih =>
    rw [insert_eq, f.semialgebraicExtension_union (isSemialgebraic_singleton a)
      hs.isSemialgebraic, ih, semialgebraicExtension_singleton, image_union, image_singleton]

/-- Extension along a composite of homomorphisms out of ordered real closed fields is the
extension along the second of the extension along the first. This holds for every set: if `s`
is not semialgebraic, both sides are empty. -/
theorem semialgebraicExtension_comp [IsRealClosed S] {T : Type*} [Field T] [LinearOrder T]
    [IsStrictOrderedRing T] (g : S →+* T) (s : Set (σ → R)) :
    (g.comp f).semialgebraicExtension s =
      g.semialgebraicExtension (f.semialgebraicExtension s) := by
  by_cases hs : IsSemialgebraic s
  · obtain ⟨_, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
    rw [f.semialgebraicExtension_setOf_sign_eval p Φ,
      (g.comp f).semialgebraicExtension_setOf_sign_eval p Φ,
      g.semialgebraicExtension_setOf_sign_eval (fun i => (p i).map f) Φ]
    simp only [map_map]
  · rw [f.semialgebraicExtension_eq_empty_of_not_isSemialgebraic hs,
      (g.comp f).semialgebraicExtension_eq_empty_of_not_isSemialgebraic hs,
      semialgebraicExtension_empty]

end OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] (f : R →+* S)

/-- In a finite block of coordinates `κ`, extension commutes with existential quantification: the
special case of `semialgebraicExtension_setOf_exists_sumElim` to which the general one reduces. -/
private theorem semialgebraicExtension_setOf_exists_sumElim_of_finite {κ : Type*}
    [_root_.Finite κ] {s : Set (σ ⊕ κ → R)} (hs : IsSemialgebraic s) :
    f.semialgebraicExtension {x | ∃ y : κ → R, Sum.elim x y ∈ s} =
      {x | ∃ y : κ → S, Sum.elim x y ∈ f.semialgebraicExtension s} := by
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  choose p₀ hp₀ using fun i ↦ (p i).exists_aeval_X_C_eq
  -- Eliminate the block `κ` from the integer models, uniformly in the ordered real closed fields
  -- of the universe `max u v`; the other coordinates and the coefficient variables are parameters.
  let g : (σ ⊕ κ) ⊕ R → κ ⊕ (σ ⊕ R) :=
    Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) (Sum.inr ∘ Sum.inr)
  obtain ⟨k, q, Ψ, h⟩ := isUniformlySemialgebraic_def.mp
    (isUniformlySemialgebraic_exists_sign_aeval_sumElim.{max u v} (fun i ↦ rename g (p₀ i)) Φ)
  -- The projection is described by `Ψ` on the polynomials with integer models `q`, over `R` and,
  -- with coefficients mapped by `f`, over `S`.
  have hR (x : σ → R) : (∃ y, Φ fun i ↦ sign (eval (Sum.elim x y) (p i))) ↔
      Ψ fun j ↦ sign (eval x (aeval (Sum.elim X C) (q j))) := by
    have := exists_sign_aeval_sumElim_iff_of_forall.{u, v} h (Sum.elim x (RingHom.id R))
    simpa only [aeval_rename, g, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl,
      Sum.elim_comp_inr, ← eval_map_aeval_X_C, hp₀, map_id] using this
  have hS (x : σ → S) : (∃ y, Φ fun i ↦ sign (eval (Sum.elim x y) ((p i).map f))) ↔
      Ψ fun j ↦ sign (eval x ((aeval (Sum.elim X C) (q j)).map f)) := by
    have := exists_sign_aeval_sumElim_iff_of_forall.{v, u} h (Sum.elim x f)
    simpa only [aeval_rename, g, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl,
      Sum.elim_comp_inr, ← eval_map_aeval_X_C, hp₀] using this
  simp only [f.semialgebraicExtension_setOf_sign_eval, mem_ofPred_eq, hR, hS]

/-- **Extension commutes with existential quantification** over any block of coordinates
(Bochnak–Coste–Roy, Proposition 5.2.1; Basu–Pollack–Roy, Proposition 2.88). Along a homomorphism
of ordered real closed fields, possibly of different universes, the extension of the projection of
a semialgebraic set forgetting the coordinates `κ` is the projection of its extension. -/
theorem semialgebraicExtension_setOf_exists_sumElim {κ : Type*} {s : Set (σ ⊕ κ → R)}
    (hs : IsSemialgebraic s) :
    f.semialgebraicExtension {x | ∃ y : κ → R, Sum.elim x y ∈ s} =
      {x | ∃ y : κ → S, Sum.elim x y ∈ f.semialgebraicExtension s} := by
  -- Membership in `s` involves only the coordinates of `κ` in a finite set `Set.range a`.
  obtain ⟨N, a, T, hT, hsT⟩ := (hs.preimage_comp Sum.swap).exists_sumElim_mem_iff
  obtain ⟨T', hT', rfl⟩ : ∃ T' : Set (σ ⊕ Set.range a → R), IsSemialgebraic T' ∧
      s = (fun z ↦ z ∘ Sum.map _root_.id (↑)) ⁻¹' T' := by
    refine ⟨_, hT.preimage_comp (Sum.elim (Sum.inr ∘ rangeFactorization a) Sum.inl), ?_⟩
    ext z
    obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
    have h : Sum.elim y x ∘ Sum.swap = Sum.elim x y := Sum.elim_swap
    simpa only [mem_preimage, h, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_map,
      Sum.elim_comp_inr, Sum.elim_comp_inl, Function.comp_assoc y,
      subtypeVal_comp_rangeFactorization, Function.comp_id] using hsT y x
  -- Every point of the finite block `Set.range a` extends to a point of the block `κ`.
  have hR (x : σ → R) := (Subtype.val_injective.surjective_comp_right (γ := R)).exists
    (p := fun y : Set.range a → R ↦ Sum.elim x y ∈ T')
  have hS (x : σ → S) := (Subtype.val_injective.surjective_comp_right (γ := S)).exists
    (p := fun y : Set.range a → S ↦ Sum.elim x y ∈ f.semialgebraicExtension T')
  simp only [f.semialgebraicExtension_preimage_comp _ hT', mem_preimage, Sum.elim_comp_map,
    Function.comp_id, ← hR, ← hS]
  exact f.semialgebraicExtension_setOf_exists_sumElim_of_finite hT'

/-- The projection forgetting the coordinate `0`, with this coordinate read from a block of one
coordinate. -/
private theorem image_tail_eq_setOf_exists_sumElim {K : Type*} {n : ℕ}
    (t : Set (Fin (n + 1) → K)) :
    Fin.tail '' t = {x | ∃ y : Unit → K, Sum.elim x y ∈
      (fun z ↦ z ∘ (Fin.cons (Sum.inr ()) Sum.inl : Fin (n + 1) → Fin n ⊕ Unit)) ⁻¹' t} := by
  have hcons (x : Fin n → K) (y : Unit → K) :
      Sum.elim x y ∘ (Fin.cons (Sum.inr ()) Sum.inl : Fin (n + 1) → _) = Fin.cons (y ()) x := by
    ext i
    cases i using Fin.cases <;> simp
  ext x
  simp only [mem_image, Fin.exists_fin_succ_pi, Fin.tail_cons, exists_eq_right, mem_preimage,
    hcons, mem_ofPred_eq]
  exact (Equiv.funUnique Unit K).symm.exists_congr_left

/-- **Extension commutes with projections** (Bochnak–Coste–Roy, Proposition 5.2.1;
Basu–Pollack–Roy, Proposition 2.88). Along a homomorphism of ordered real closed fields, possibly
of different universes, the extension of the projection of a semialgebraic set forgetting the
coordinate `0` is the projection of its extension. -/
@[simp]
theorem semialgebraicExtension_image_tail {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) :
    f.semialgebraicExtension (Fin.tail '' s) = Fin.tail '' f.semialgebraicExtension s := by
  rw [image_tail_eq_setOf_exists_sumElim, image_tail_eq_setOf_exists_sumElim,
    f.semialgebraicExtension_setOf_exists_sumElim (hs.preimage_comp _),
    f.semialgebraicExtension_preimage_comp _ hs]

end RingHom
