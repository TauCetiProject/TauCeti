/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.FieldTheory.RealClosure.Hom
import Mathlib.Basic.Finite.Sum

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

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Definition 5.1.2, Propositions 5.1.3–5.1.4 and Remark 5.1.5, pp. 98–99.
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §2.5.3, p. 72.
-/

public section

namespace RingHom

open TauCeti MvPolynomial SignType Set

variable {σ R S : Type*}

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

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [CommRing S] [LinearOrder S] [IsOrderedRing S] [Nontrivial S]
  (f : R →+* S) {s t : Set (σ → R)}

/-- **Trace of extension** (Bochnak–Coste–Roy, Remark 5.1.5). Over a real closed field
the points of a semialgebraic set are exactly those mapping into its extension. -/
@[simp]
theorem preimage_semialgebraicExtension (hs : IsSemialgebraic s) :
    (fun x : σ → R => f ∘ x) ⁻¹' f.semialgebraicExtension s = s :=
  f.preimage_semialgebraicExtension_of_strictMono f.strictMono_of_isRealClosed hs

/-- Extension from a real closed field preserves and reflects inclusion of semialgebraic sets
(Bochnak–Coste–Roy, Proposition 5.1.4). -/
@[simp]
theorem semialgebraicExtension_subset_semialgebraicExtension_iff
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    f.semialgebraicExtension s ⊆ f.semialgebraicExtension t ↔ s ⊆ t :=
  f.semialgebraicExtension_subset_iff_of_strictMono f.strictMono_of_isRealClosed hs ht

end RingHom
