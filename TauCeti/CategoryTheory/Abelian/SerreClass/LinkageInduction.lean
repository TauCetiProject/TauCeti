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
import TauCeti.CategoryTheory.Abelian.SerreClass.Coxeter
import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty

/-!
# The induction for the strong linkage principle

Let `W` be a Coxeter group acting on a set of weights, let `D` be a set of weights with a transitive
relation `y ≺ x` that is well-founded on `D`, and let `L σ` be simple objects of an abelian
category, one for each weight `σ`. Let `H j μ` be objects for `j : ℕ` and a weight `μ`. The example
is the cohomology `H j μ = Hʲ(μ)` of the line bundles on a flag variety, or its quantum analogue,
with the dot action, the set `D` of the weights `λ` with `λ + ρ` dominant, and as relation `y ↑ x`
(strong linkage) with `y ≠ x`.

Fix `x ∈ D` and call an object small if it is filtered by the `L σ` with `σ ≺ x`. Suppose that `H (j
+ 1) (sᵢw • x)` maps to `H j (w • x)` by an isomorphism modulo small objects, for `ℓ (sᵢw) = ℓ w +
1`, as soon as all `H k (v • y)` with `y ≺ x` are small. Suppose also that `H 0 (w • x)` is small
for `w ≠ 1`, that `H j (w₀ • x)` is small for `j > ℓ w₀`, and that the image of every map from `H (ℓ
w₀) (w₀ • x)` to `H 0 x` is filtered by `L x` and the `L σ` with `σ ≺ x`. Then every composition
factor of `H j (w • x)` is `L σ` with `σ = x` or `σ ≺ x`, and `σ ≺ x` if `j ≠ ℓ w`.

In the example the first condition comes from the maps between the cohomology modules of rank one,
by `CategoryTheory.Functor.isoModSerre_rightDerived_map_of_hasFiniteFlag`. For `w ≠ 1` and `j > ℓ
w₀` the two cohomology objects are zero, and the image in the last condition is zero or `L x`.

## Main results

* `CoxeterSystem.filteredBy_insert_smul`, `CoxeterSystem.filteredBy_smul_of_ne_length`: the two
  statements above.
* `CoxeterSystem.exists_iso_of_subquotient_smul`: the first statement for one composition factor.

## References

* H. H. Andersen, *The strong linkage principle*, J. reine angew. Math. 315 (1980), 53-59.
* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), §3.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.ExactStructure

namespace CoxeterSystem

variable {A Λ B W : Type*} [Category* A] [Abelian A] [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) [MulAction W Λ] {L : Λ → A} [∀ σ, Simple (L σ)] {D : Set Λ}
  {r : Λ → Λ → Prop} [IsTrans Λ r] {H : ℕ → Λ → A} {w₀ : W}

local prefix:100 "ℓ " => cs.length

variable (hr : D.WellFoundedOn r)
  (hstep : ∀ x ∈ D, (∀ y ∈ D, r y x → ∀ (v : W) k, filteredBy L {σ | r σ x} (H k (v • y))) →
    ∀ i w, ¬ cs.IsLeftDescent w i → ∀ j, ∃ f : H (j + 1) ((cs.simple i * w) • x) ⟶ H j (w • x),
      (filteredBy L {σ | r σ x}).isoModSerre f)
  (hzero : ∀ x ∈ D, ∀ w : W, w ≠ 1 → filteredBy L {σ | r σ x} (H 0 (w • x)))
  (htop : ∀ x ∈ D, ∀ j, cs.length w₀ < j → filteredBy L {σ | r σ x} (H j (w₀ • x)))
  (himage : ∀ x ∈ D, ∀ f : H (cs.length w₀) (w₀ • x) ⟶ H 0 x,
    filteredBy L (insert x {σ | r σ x}) (image f))
include hr hstep hzero htop himage

/-- Every composition factor of `H j (w • x)` is `L σ` with `σ = x` or `σ ≺ x`. -/
theorem filteredBy_insert_smul {x : Λ} (hx : x ∈ D) (w : W) (j : ℕ) :
    filteredBy L (insert x {σ | r σ x}) (H j (w • x)) := by
  revert w j
  refine hr.induction (P := fun x => ∀ w j, filteredBy L (insert x {σ | r σ x}) (H j (w • x))) hx
    fun x hx ih w j => ?_
  have hS := hstep x hx fun y hy hyx v k =>
    filteredBy_mono (Set.insert_subset hyx fun _ h => _root_.trans h hyx) _ (ih y hy hyx v k)
  have hle : filteredBy L {σ | r σ x} ≤ filteredBy L (insert x {σ | r σ x}) :=
    filteredBy_mono (Set.subset_insert _ _)
  rcases lt_trichotomy j (ℓ w) with h | rfl | h
  · exact hle _ (cs.prop_of_lt_length _ (G := fun j w => H j (w • x))
      (fun i w hw j => (hS i w hw j).imp fun _ hf => hf.1) (hzero x hx) h)
  · have key (v : W) : ∃ f : H (ℓ v) (v • x) ⟶ H 0 x,
        (filteredBy L (insert x {σ | r σ x})).isoModSerre f := by
      obtain ⟨f, hf⟩ := cs.exists_hom_add_length _ (G := fun j w => H j (w • x)) hS 0 v
      have h : ∃ f : H (0 + ℓ v) (v • x) ⟶ H 0 ((1 : W) • x),
          (filteredBy L (insert x {σ | r σ x})).isoModSerre f := ⟨f, hle _ hf.1, hle _ hf.2⟩
      rwa [zero_add, one_smul] at h
    obtain ⟨f, hf⟩ := key w
    obtain ⟨g, hg⟩ := key w₀
    -- `H 0 x` is an extension of the cokernel of `g` by the image of `g`.
    rw [ObjectProperty.prop_iff_of_isoModSerre _ hf]
    have hc : filteredBy L (insert x {σ | r σ x}) (cokernel (image.ι g)) :=
      ObjectProperty.prop_of_iso _ (cokernelImageι g).symm
        ((ObjectProperty.epiModSerre_iff _ g).1 hg.2)
    exact ObjectProperty.prop_of_epiModSerre _ (f := image.ι g) hc (himage x hx g)
  · exact hle _ (cs.prop_of_length_lt _ (G := fun j w => H j (w • x)) hS (htop x hx) h)

/-- For `j ≠ ℓ w`, every composition factor of `H j (w • x)` is `L σ` with `σ ≺ x`. -/
theorem filteredBy_smul_of_ne_length {x : Λ} (hx : x ∈ D) {w : W} {j : ℕ} (hj : j ≠ ℓ w) :
    filteredBy L {σ | r σ x} (H j (w • x)) := by
  have hS := hstep x hx fun y hy hyx v k =>
    filteredBy_mono (Set.insert_subset hyx fun _ h => _root_.trans h hyx) _
      (cs.filteredBy_insert_smul hr hstep hzero htop himage hy v k)
  rcases hj.lt_or_gt with h | h
  · exact cs.prop_of_lt_length _ (G := fun j w => H j (w • x))
      (fun i w hw j => (hS i w hw j).imp fun _ hf => hf.1) (hzero x hx) h
  · exact cs.prop_of_length_lt _ (G := fun j w => H j (w • x)) hS (htop x hx) h

/-- **The strong linkage principle, abstractly.** Every simple quotient `S` of a subobject of
`H j (w • x)` is isomorphic to `L σ` with `σ = x` or `σ ≺ x`. -/
theorem exists_iso_of_subquotient_smul {x : Λ} (hx : x ∈ D) {w : W} {j : ℕ} {Y S : A} [Simple S]
    (i : Y ⟶ H j (w • x)) [Mono i] (p : Y ⟶ S) [Epi p] :
    ∃ σ, (σ = x ∨ r σ x) ∧ Nonempty (S ≅ L σ) :=
  exists_iso_of_filteredBy <| ObjectProperty.prop_of_epi _ p <| ObjectProperty.prop_of_mono _ i <|
    cs.filteredBy_insert_smul hr hstep hzero htop himage hx w j

end CoxeterSystem
