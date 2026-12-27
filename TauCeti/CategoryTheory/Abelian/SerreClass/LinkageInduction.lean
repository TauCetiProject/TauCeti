/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Order.WellFoundedSet
public import TauCeti.CategoryTheory.Abelian.SerreClass.FiniteFlag
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.SerreClass.Coxeter
import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty

/-!
# The induction for the strong linkage principle

Let `W` be a Coxeter group, let `Λ` be a set of weights with a transitive relation `y ≺ x`, and let
`D` be a subset of `Λ` on which this relation is well-founded. Let `L σ` be simple objects of an
abelian category, whose labels `σ` have weights `wt σ` in `Λ`. Let `H j w x` be objects for `j : ℕ`,
`w : W` and `x : Λ`.

The example is the cohomology `H j w x = Hʲ(w · x)` of the line bundles on a flag variety, or its
quantum analogue, where `w · x` is the dot action. There `Λ` is the weight lattice, `D` is the set
of the weights `x` with `x + ρ` dominant, `y ≺ x` means that `y` is strongly linked to `x` and
`y ≠ x`, the labels are the dominant weights, and `wt` is their inclusion into `Λ`. The dot action
is not assumed to be an instance of an action, and only the weights `w · x` with `x ∈ D` matter.

Fix `x ∈ D` and call an object small if it is filtered by the `L σ` with `wt σ ≺ x`. The hypotheses
are:

* if all `H k v y` with `y ∈ D` and `y ≺ x` are small, then `H (j + 1) (sᵢw) x` maps to `H j w x` by
  an isomorphism modulo small objects, for `ℓ (sᵢw) = ℓ w + 1`;
* `H 0 w x` is small for `w ≠ 1`, and `H j w₀ x` is small for `j > ℓ w₀`;
* the image of every map from `H (ℓ w₀) w₀ x` to `H 0 1 x` is filtered by the `L σ` with `wt σ = x`
  or `wt σ ≺ x`.

Then `H j w x` is filtered by the `L σ` with `wt σ = x` or `wt σ ≺ x`, and it is small if `j ≠ ℓ w`.

In the example the first hypothesis comes from the maps between the cohomology modules of rank one,
by `CategoryTheory.Functor.isoModSerre_rightDerived_map_of_hasFiniteFlag`. The objects in the second
hypothesis are zero. The image in the last hypothesis is zero or `L x` if `x` is dominant. If `x` is
not dominant, then `H⁰(x) = 0`, and no label has the weight `x`.

## Main results

* `CoxeterSystem.filteredBy_eq_or_rel`, `CoxeterSystem.filteredBy_rel_of_ne_length`: the two
  statements above.
* `CoxeterSystem.exists_iso_of_subquotient`: the first statement for one composition factor.

## References

* H. H. Andersen, *The strong linkage principle*, J. reine angew. Math. 315 (1980), 53-59.
* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), §3.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.ExactStructure

namespace CoxeterSystem

variable {A B I W Λ : Type*} [Category* A] [Abelian A] [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) {L : I → A} [∀ σ, Simple (L σ)] {wt : I → Λ} {D : Set Λ}
  {r : Λ → Λ → Prop} [IsTrans Λ r] {H : ℕ → W → Λ → A} {w₀ : W}

local prefix:100 "ℓ " => cs.length

variable (hr : D.WellFoundedOn r)
  (hstep : ∀ x ∈ D, (∀ y ∈ D, r y x → ∀ k v, filteredBy L {σ | r (wt σ) x} (H k v y)) →
    ∀ i w, ¬ cs.IsLeftDescent w i → ∀ j, ∃ f : H (j + 1) (cs.simple i * w) x ⟶ H j w x,
      (filteredBy L {σ | r (wt σ) x}).isoModSerre f)
  (hzero : ∀ x ∈ D, ∀ w, w ≠ 1 → filteredBy L {σ | r (wt σ) x} (H 0 w x))
  (htop : ∀ x ∈ D, ∀ j, cs.length w₀ < j → filteredBy L {σ | r (wt σ) x} (H j w₀ x))
  (himage : ∀ x ∈ D, ∀ f : H (cs.length w₀) w₀ x ⟶ H 0 1 x,
    filteredBy L {σ | wt σ = x ∨ r (wt σ) x} (image f))
include hr hstep hzero htop himage

/-- Both statements for `x` follow from the first one for the `y ∈ D` with `y ≺ x`, so they are
proved in one induction. -/
private theorem filteredBy_and {x : Λ} (hx : x ∈ D) : ∀ j w,
    filteredBy L {σ | wt σ = x ∨ r (wt σ) x} (H j w x) ∧
      (j ≠ ℓ w → filteredBy L {σ | r (wt σ) x} (H j w x)) := by
  refine hr.induction (P := fun x => ∀ j w,
    filteredBy L {σ | wt σ = x ∨ r (wt σ) x} (H j w x) ∧
      (j ≠ ℓ w → filteredBy L {σ | r (wt σ) x} (H j w x))) hx fun x hx ih => ?_
  have hsub {y : Λ} (hyx : r y x) : {σ | wt σ = y ∨ r (wt σ) y} ⊆ {σ | r (wt σ) x} := by
    rintro σ (rfl | h)
    exacts [hyx, _root_.trans h hyx]
  have hS := hstep x hx fun y hy hyx k v => filteredBy_mono (hsub hyx) _ (ih y hy hyx k v).1
  have hle : filteredBy L {σ | r (wt σ) x} ≤ filteredBy L {σ | wt σ = x ∨ r (wt σ) x} :=
    filteredBy_mono fun _ => Or.inr
  have hne {j : ℕ} {w : W} (hj : j ≠ ℓ w) : filteredBy L {σ | r (wt σ) x} (H j w x) := by
    rcases hj.lt_or_gt with h | h
    · exact cs.prop_of_lt_length _ (G := fun j w => H j w x)
        (fun i w hw j => (hS i w hw j).imp fun _ hf => hf.1) (hzero x hx) h
    · exact cs.prop_of_length_lt _ (G := fun j w => H j w x) hS (htop x hx) h
  have key (v : W) : ∃ f : H (ℓ v) v x ⟶ H 0 1 x,
      (filteredBy L {σ | wt σ = x ∨ r (wt σ) x}).isoModSerre f := by
    obtain ⟨f, hf⟩ := cs.exists_hom_add_length _ (G := fun j w => H j w x) hS 0 v
    have h : ∃ f : H (0 + ℓ v) v x ⟶ H 0 1 x,
        (filteredBy L {σ | wt σ = x ∨ r (wt σ) x}).isoModSerre f := ⟨f, hle _ hf.1, hle _ hf.2⟩
    rwa [zero_add] at h
  refine fun j w => ⟨?_, hne⟩
  by_cases hj : j = ℓ w
  · subst hj
    obtain ⟨f, hf⟩ := key w
    obtain ⟨g, hg⟩ := key w₀
    -- `H 0 1 x` is an extension of the cokernel of `g` by the image of `g`.
    rw [ObjectProperty.prop_iff_of_isoModSerre _ hf]
    exact ObjectProperty.prop_X₂_of_shortExact _ (ShortComplex.shortExact_image_ι_cokernel_π g)
      (himage x hx g) hg.2
  · exact hle _ (hne hj)

/-- `H j w x` is filtered by the `L σ` with `wt σ = x` or `wt σ ≺ x`. -/
theorem filteredBy_eq_or_rel {x : Λ} (hx : x ∈ D) (j : ℕ) (w : W) :
    filteredBy L {σ | wt σ = x ∨ r (wt σ) x} (H j w x) :=
  (cs.filteredBy_and hr hstep hzero htop himage hx j w).1

/-- For `j ≠ ℓ w`, `H j w x` is filtered by the `L σ` with `wt σ ≺ x`. -/
theorem filteredBy_rel_of_ne_length {x : Λ} (hx : x ∈ D) {j : ℕ} {w : W} (hj : j ≠ ℓ w) :
    filteredBy L {σ | r (wt σ) x} (H j w x) :=
  (cs.filteredBy_and hr hstep hzero htop himage hx j w).2 hj

/-- **The strong linkage principle, abstractly.** Every simple quotient `S` of a subobject of
`H j w x` is isomorphic to `L σ` for a label `σ` with `wt σ = x` or `wt σ ≺ x`. -/
theorem exists_iso_of_subquotient {x : Λ} (hx : x ∈ D) {j : ℕ} {w : W} {Y S : A} [Simple S]
    (i : Y ⟶ H j w x) [Mono i] (p : Y ⟶ S) [Epi p] :
    ∃ σ, (wt σ = x ∨ r (wt σ) x) ∧ Nonempty (S ≅ L σ) :=
  exists_iso_of_filteredBy <| ObjectProperty.prop_of_epi _ p <| ObjectProperty.prop_of_mono _ i <|
    cs.filteredBy_eq_or_rel hr hstep hzero htop himage hx j w

end CoxeterSystem
