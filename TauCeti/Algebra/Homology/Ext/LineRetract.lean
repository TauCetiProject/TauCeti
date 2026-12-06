/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.Algebra.Homology.Ext.LineIntegration

import TauCeti.Logic.Function.Basic

/-!
# Line-integration compatibility and retractions for the finite Leray–Hirsch property

This file connects the finite Leray–Hirsch property
(`TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch`) with line integration along an abstract
projective line formula (`TauCeti.Algebra.Homology.Ext.LineIntegration`), providing the finite-sum
and Thom-type retraction steps used to descend `IsFiniteLerayHirsch` across products with `ℙ¹`.

## Main results

* `CategoryTheory.Abelian.TotalExt.lerayHirsch_lineIntegrate`,
  `CategoryTheory.Abelian.TotalExt.lerayHirsch_lineBaseCoeff`: compatibility of `lerayHirsch` with
  `lineIntegrate` and `lineBaseCoeff` when the target summand maps intertwine `lineMap`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_sum_retract`: stability of
  `IsFiniteLerayHirsch` when the identity on `TotalExt` factors as a finite sum `∑ j ∈ t, r j ∘ s j`
  of operations through `N'` compatible with `lerayHirsch`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_lineIntegrate_retract`: descent of
  `IsFiniteLerayHirsch` from `N'` to `N` when a finite sum `∑ j ∈ t, r j (s j x)` equals
  `P(x) · (η + P(ξ))` and the line formula holds at `N`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_lineRetract`: single-operation Thom
  retraction specialization with `r (s x) = P(x) · η`.

## References

* SGA 5, Exposé VII (the projective bundle formula).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Univ. Press, 1994, §3.4.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/Duality/LineIntegration.lean`
(`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_retract`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_integrate_params`) and
`src/Lib/PadicComparison/Duality/GoodPairs.lean`
(`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_prod_projLine`).
-/

public section

open CategoryTheory Limits DirectSum

universe w w' w₁ w₂ v u v' u' v₁ u₁ v₂ u₂ uI uJ

namespace CategoryTheory.Abelian.TotalExt

section LineNaturality

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [HasExt.{w₁} C']
  {D' : Type u₂} [Category.{v₂} D'] [Abelian D'] [HasExt.{w₂} D']
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {P : C ⥤ C'} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {Q : D ⥤ D'} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {I : Type uI} [DecidableEq I] {L : C} {F : D} (θ : I → TotalExt.{w'} (Φ.obj L) F)
  {ηL : TotalExt.{w₁} (P.obj L) (P.obj L)} {ηF : TotalExt.{w₂} (Q.obj F) (Q.obj F)}

/-- Compatibility of `lerayHirsch` with `lineIntegrate`: if each summand map `g' i` intertwines
`lineMap P ηL N` and `lineMap Q ηF (Φ.obj N)` along `x ↦ comp (map Φ x) (θ i)`, then `lerayHirsch`
intertwines componentwise `lineIntegrate` with `lineIntegrate` on the direct-sum target. -/
theorem lerayHirsch_lineIntegrate {N : C}
    (hL : Function.Bijective (lineMap P ηL N))
    (hF : Function.Bijective (lineMap Q ηF (Φ.obj N)))
    (g' : I → TotalExt.{w₁} (P.obj N) (P.obj L) →+ TotalExt.{w₂} (Q.obj (Φ.obj N)) (Q.obj F))
    (hg : ∀ i a b, g' i (lineMap P ηL N (a, b)) =
      lineMap Q ηF (Φ.obj N) (comp (map Φ a) (θ i), comp (map Φ b) (θ i)))
    (w : ⨁ _ : I, TotalExt.{w₁} (P.obj N) (P.obj L)) :
    lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ lineIntegrate hL) w) =
      lineIntegrate hF (DirectSum.toAddMonoid g' w) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    simpa [DirectSum.map_of, lerayHirsch_of] using
      lineIntegrate_naturality hL hF (f := (comp.flip (θ i)).comp (map Φ)) (f' := g' i)
        (fun a b ↦ by simpa [lineMap_apply] using hg i a b) x
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

/-- Compatibility of `lerayHirsch` with `lineBaseCoeff`: under the same intertwining hypothesis as
`lerayHirsch_lineIntegrate`, `lerayHirsch` intertwines componentwise `lineBaseCoeff` with
`lineBaseCoeff` on the direct-sum target. -/
theorem lerayHirsch_lineBaseCoeff {N : C}
    (hL : Function.Bijective (lineMap P ηL N))
    (hF : Function.Bijective (lineMap Q ηF (Φ.obj N)))
    (g' : I → TotalExt.{w₁} (P.obj N) (P.obj L) →+ TotalExt.{w₂} (Q.obj (Φ.obj N)) (Q.obj F))
    (hg : ∀ i a b, g' i (lineMap P ηL N (a, b)) =
      lineMap Q ηF (Φ.obj N) (comp (map Φ a) (θ i), comp (map Φ b) (θ i)))
    (w : ⨁ _ : I, TotalExt.{w₁} (P.obj N) (P.obj L)) :
    lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ lineBaseCoeff hL) w) =
      lineBaseCoeff hF (DirectSum.toAddMonoid g' w) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    simpa [DirectSum.map_of, lerayHirsch_of] using
      lineBaseCoeff_naturality hL hF (f := (comp.flip (θ i)).comp (map Φ)) (f' := g' i)
        (fun a b ↦ by simpa [lineMap_apply] using hg i a b) x
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

end LineNaturality

section SumRetract

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {I : Type uI} {L : C} {F : D} (θ : I → TotalExt.{w'} (Φ.obj L) F)

/-- Stability of `IsFiniteLerayHirsch` under finite-sum retractions on `TotalExt`: if the identity
on `TotalExt N L` and `TotalExt (Φ.obj N) F` factors as finite sums `∑ j ∈ t, r j ∘ s j` and
`∑ j ∈ t, r' j ∘ s' j` through `N'` compatible with `lerayHirsch`, then
`IsFiniteLerayHirsch Φ θ N'` implies `IsFiniteLerayHirsch Φ θ N`. -/
theorem isFiniteLerayHirsch_of_sum_retract {J : Type uJ} (t : Finset J) {N N' : C}
    (r : J → TotalExt.{w} N' L →+ TotalExt.{w} N L)
    (s : J → TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : J → TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w'} (Φ.obj N) F)
    (s' : J → TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, ∑ j ∈ t, r j (s j x) = x) (hrs' : ∀ y, ∑ j ∈ t, r' j (s' j y) = y)
    (hr : ∀ j ∈ t, ∀ w, r' j (lerayHirsch Φ θ N' w) =
      lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ r j) w))
    (hs : ∀ j ∈ t, ∀ w, s' j (lerayHirsch Φ θ N w) =
      lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s j) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N := by
  obtain ⟨hN'bij, hN'fin⟩ := (isFiniteLerayHirsch_iff Φ θ N').mp hN'
  let a : (⨁ _ : I, TotalExt.{w} N L) → (t → ⨁ _ : I, TotalExt.{w} N' L) :=
    fun w j ↦ DirectSum.map (fun _ ↦ s j.val) w
  let c : (t → ⨁ _ : I, TotalExt.{w} N' L) → (⨁ _ : I, TotalExt.{w} N L) :=
    fun f ↦ ∑ j : t, DirectSum.map (fun _ ↦ r j.val) (f j)
  let b : TotalExt.{w'} (Φ.obj N) F → (t → TotalExt.{w'} (Φ.obj N') F) :=
    fun y j ↦ s' j.val y
  let d : (t → TotalExt.{w'} (Φ.obj N') F) → TotalExt.{w'} (Φ.obj N) F :=
    fun g ↦ ∑ j : t, r' j.val (g j)
  refine (isFiniteLerayHirsch_iff Φ θ N).mpr ⟨Function.bijective_of_retract
    (a := a) (b := b) (c := c) (d := d) (Φ' := fun f j ↦ lerayHirsch Φ θ N' (f j))
    (Function.Bijective.piMap fun _ ↦ hN'bij)
    (fun w ↦ funext fun j ↦ (hs j.val j.property w).symm)
    (fun f ↦ by simp [c, d, map_sum, Finset.sum_congr rfl fun j _ ↦ hr j.val j.property (f j)])
    (fun w ↦ by
      classical
      induction w using DirectSum.induction_on with
      | zero => simp [a, c]
      | of i x =>
        simp only [a, c, DirectSum.map_of, ← map_sum]
        rw [Finset.sum_coe_sort t (fun j ↦ r j (s j x)), hrs]
      | add w₁ w₂ h₁ h₂ =>
        simpa [a, c, map_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) h₁ h₂)
    (fun y ↦ by
      simp only [b, d]
      rw [Finset.sum_coe_sort t (fun j ↦ r' j (s' j y)), hrs']), ?_⟩
  exact Finite.of_injective (fun x (j : t) ↦ s j.val x) fun x₁ x₂ hx ↦ by
    have h := congrArg (fun f : t → TotalExt.{w} N' L ↦ ∑ j : t, r j.val (f j)) hx
    rw [Finset.sum_coe_sort t (fun j ↦ r j (s j x₁)),
      Finset.sum_coe_sort t (fun j ↦ r j (s j x₂)), hrs, hrs] at h
    exact h

end SumRetract

section LineRetract

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [HasExt.{w₁} C']
  {D' : Type u₂} [Category.{v₂} D'] [Abelian D'] [HasExt.{w₂} D']
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {P : C ⥤ C'} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {Q : D ⥤ D'} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {I : Type uI} [DecidableEq I] {L : C} {F : D} (θ : I → TotalExt.{w'} (Φ.obj L) F)
  {ηL : TotalExt.{w₁} (P.obj L) (P.obj L)} {ηF : TotalExt.{w₂} (Q.obj F) (Q.obj F)}

/-- Descent of `IsFiniteLerayHirsch` via line integration and a finite-sum retraction: if
`∑ j ∈ t, r j (s j x) = P(x) · (ηL + P(ξL))` and `∑ j ∈ t, r' j (s' j y) = Q(y) · (ηF + Q(ξF))`
compatibly with `lerayHirsch`, then `IsFiniteLerayHirsch Φ θ N'` implies
`IsFiniteLerayHirsch Φ θ N`. -/
theorem isFiniteLerayHirsch_of_lineIntegrate_retract {J : Type uJ} (t : Finset J) {N N' : C}
    (hL : Function.Bijective (lineMap P ηL N))
    (hF : Function.Bijective (lineMap Q ηF (Φ.obj N)))
    (g' : I → TotalExt.{w₁} (P.obj N) (P.obj L) →+ TotalExt.{w₂} (Q.obj (Φ.obj N)) (Q.obj F))
    (hg : ∀ i a b, g' i (lineMap P ηL N (a, b)) =
      lineMap Q ηF (Φ.obj N) (comp (map Φ a) (θ i), comp (map Φ b) (θ i)))
    (r : J → TotalExt.{w} N' L →+ TotalExt.{w₁} (P.obj N) (P.obj L))
    (s : J → TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : J → TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w₂} (Q.obj (Φ.obj N)) (Q.obj F))
    (s' : J → TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (ξL : TotalExt.{w} L L) (ξF : TotalExt.{w'} F F)
    (hrs : ∀ x, ∑ j ∈ t, r j (s j x) = comp (map P x) (ηL + map P ξL))
    (hrs' : ∀ y, ∑ j ∈ t, r' j (s' j y) = comp (map Q y) (ηF + map Q ξF))
    (hr : ∀ j ∈ t, ∀ w, r' j (lerayHirsch Φ θ N' w) =
      DirectSum.toAddMonoid g' (DirectSum.map (fun _ ↦ r j) w))
    (hs : ∀ j ∈ t, ∀ w, s' j (lerayHirsch Φ θ N w) =
      lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s j) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N := by
  refine isFiniteLerayHirsch_of_sum_retract Φ θ t
    (fun j ↦ (lineIntegrate hL).comp (r j)) s (fun j ↦ (lineIntegrate hF).comp (r' j)) s'
    (fun x ↦ by
      simp only [AddMonoidHom.comp_apply]
      rw [← map_sum, hrs, lineIntegrate_comp_add_map])
    (fun y ↦ by
      simp only [AddMonoidHom.comp_apply]
      rw [← map_sum, hrs', lineIntegrate_comp_add_map])
    (fun j hj w ↦ by
      simp only [AddMonoidHom.comp_apply, hr j hj, ← lerayHirsch_lineIntegrate Φ θ hL hF g' hg]
      congr 1; ext i; simp)
    hs hN'

/-- **Abstract Thom retraction for `IsFiniteLerayHirsch`.** If a single pair `(r, s)` compatible
with `lerayHirsch` satisfies `r (s x) = P(x) · ηL` and `r' (s' y) = Q(y) · ηF`, then
`IsFiniteLerayHirsch Φ θ N'` implies `IsFiniteLerayHirsch Φ θ N`. -/
theorem isFiniteLerayHirsch_of_lineRetract {N N' : C}
    (hL : Function.Bijective (lineMap P ηL N))
    (hF : Function.Bijective (lineMap Q ηF (Φ.obj N)))
    (g' : I → TotalExt.{w₁} (P.obj N) (P.obj L) →+ TotalExt.{w₂} (Q.obj (Φ.obj N)) (Q.obj F))
    (hg : ∀ i a b, g' i (lineMap P ηL N (a, b)) =
      lineMap Q ηF (Φ.obj N) (comp (map Φ a) (θ i), comp (map Φ b) (θ i)))
    (r : TotalExt.{w} N' L →+ TotalExt.{w₁} (P.obj N) (P.obj L))
    (s : TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w₂} (Q.obj (Φ.obj N)) (Q.obj F))
    (s' : TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, r (s x) = comp (map P x) ηL)
    (hrs' : ∀ y, r' (s' y) = comp (map Q y) ηF)
    (hr : ∀ w, r' (lerayHirsch Φ θ N' w) =
      DirectSum.toAddMonoid g' (DirectSum.map (fun _ ↦ r) w))
    (hs : ∀ w, s' (lerayHirsch Φ θ N w) =
      lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N :=
  isFiniteLerayHirsch_of_lineIntegrate_retract Φ θ {()} hL hF g' hg
    (fun _ ↦ r) (fun _ ↦ s) (fun _ ↦ r') (fun _ ↦ s') 0 0
    (fun x ↦ by simpa using hrs x) (fun y ↦ by simpa using hrs' y)
    (fun _ _ ↦ hr) (fun _ _ ↦ hs) hN'

end LineRetract

end CategoryTheory.Abelian.TotalExt
