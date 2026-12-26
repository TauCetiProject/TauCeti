/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Lifting finitely many morphisms with non-closed centres

Let `s i : Spec (V i) ⟶ X` be finitely many morphisms from spectra of local rings, and call the
image of the closed point of `Spec (V i)` the *centre* of a morphism out of it. Suppose given a
family of schemes `π a : Z a ⟶ X` over `X` in which every member can be refined to separate any
one of the `s i`: there are a member `π b` and a closed morphism `g : Z b ⟶ Z a` over `X` such
that `s i` lifts to `Z b` with a centre that is not a closed point, and every lift of an `s k` to
`Z a` with a non-closed centre lifts further along `g`. Then a single member of the family
separates all of them: every `s i` lifts to it with a centre that is not a closed point
(`TauCeti.AlgebraicGeometry.exists_forall_lift_not_isClosed`).

The proof separates the morphisms one at a time. A lift with a non-closed centre stays so along
each refinement `g`, since the image under the closed map `g` of a closed point is closed.

This is the step from one valuation to finitely many in Zariski's separation of the curves
contracted by a birational morphism of surfaces, both for towers of point blowups and for
sequences of normalized blowups of models of curves.

## Main results

* `TauCeti.AlgebraicGeometry.exists_forall_lift_not_isClosed`: a family of schemes over `X` whose
  members can be refined to separate any one of finitely many morphisms from spectra of local
  rings has a member separating all of them.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Separating finitely many morphisms one at a time.** Let `π a : Z a ⟶ X` be a nonempty
family of schemes over `X`, and `s i : Spec (V i) ⟶ X`, for `i` in a finite type, morphisms from
spectra of local rings. Suppose that for each member `a` and each `j` there are a member `b` and a
closed morphism `g : Z b ⟶ Z a` over `X` such that `s j` lifts to `Z b` with a centre that is not
a closed point, and every lift of an `s i` to `Z a` with a centre that is not a closed point lifts
along `g`. Then some member `Z a` receives lifts of all the `s i` whose centres are not closed
points. -/
theorem exists_forall_lift_not_isClosed {X : Scheme.{u}} {A : Type*} [Nonempty A]
    {Z : A → Scheme.{u}} (π : ∀ a, Z a ⟶ X) {ι : Type*} [Finite ι] {V : ι → CommRingCat.{u}}
    [∀ i, IsLocalRing (V i)] (s : ∀ i, Spec (V i) ⟶ X)
    (h : ∀ a j, ∃ (b : A) (g : Z b ⟶ Z a), IsClosedMap g ∧ g ≫ π a = π b ∧
      (∃ t : Spec (V j) ⟶ Z b, t ≫ π b = s j ∧ ¬ IsClosed {t (closedPoint (V j))}) ∧
      ∀ i (t : Spec (V i) ⟶ Z a), t ≫ π a = s i → ¬ IsClosed {t (closedPoint (V i))} →
        ∃ t' : Spec (V i) ⟶ Z b, t' ≫ g = t) :
    ∃ a, ∀ i, ∃ t : Spec (V i) ⟶ Z a, t ≫ π a = s i ∧ ¬ IsClosed {t (closedPoint (V i))} := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ S : Finset ι, ∃ a, ∀ i ∈ S,
      ∃ t : Spec (V i) ⟶ Z a, t ≫ π a = s i ∧ ¬ IsClosed {t (closedPoint (V i))} by
    obtain ⟨a, ha⟩ := H Finset.univ
    exact ⟨a, fun i ↦ ha i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary A, by simp⟩
  | insert j S _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, g, hg, hgπ, ⟨t, ht, htc⟩, hlift⟩ := h a j
    refine ⟨b, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨t, ht, htc⟩
    -- A centre that is not closed stays so along the closed map `g`.
    obtain ⟨t₀, ht₀, hc₀⟩ := ha i hi
    obtain ⟨t₁, rfl⟩ := hlift i t₀ ht₀ hc₀
    refine ⟨t₁, by rw [← hgπ, ← Category.assoc, ht₀], fun hc ↦ hc₀ ?_⟩
    have hc' := hg {t₁ (closedPoint (V i))} hc
    rw [Set.image_singleton] at hc'
    exact hc'

end TauCeti.AlgebraicGeometry
