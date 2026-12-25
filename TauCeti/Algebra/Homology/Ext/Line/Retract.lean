/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.Algebra.Homology.Ext.Line.Integration

/-!
# Line-integration compatibility and retractions for the finite Leray–Hirsch property

This file connects the finite Leray–Hirsch property
(`TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch`) with line integration along an abstract
projective line formula (`TauCeti.Algebra.Homology.Ext.Line.Integration`), providing the
finite-sum and Thom-type line retraction steps used to descend `IsFiniteLerayHirsch` across
products with `ℙ¹`.

## Main results

* `CategoryTheory.Abelian.TotalExt.bijective_lerayHirsch_iff_bijective_lineMap`: for a family `θ`
  indexed by `Bool` with `θ true = 1`, the Leray–Hirsch map is bijective if and only if the
  line-formula map `lineMap Φ (θ false)` is.
* `CategoryTheory.Abelian.TotalExt.lerayHirsch_lineIntegrate`,
  `CategoryTheory.Abelian.TotalExt.lerayHirsch_lineBaseCoeff`: `lerayHirsch Φ θ N` applied after
  componentwise `lineIntegrate hL` (resp. `lineBaseCoeff hL`) equals `lineIntegrate hF` (resp.
  `lineBaseCoeff hF`) applied after `DirectSum.toAddMonoid g'`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_sum_lineRetract`: descent of
  `IsFiniteLerayHirsch` from `N'` to `N` when a finite sum `∑ j ∈ t, r j (s j x)` equals
  `P(x) · (η + P(ξ))` and the line formula holds at `N`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_lineRetract`: single-operation Thom
  retraction specialization with `r (s x) = P(x) · η` when the line formula holds at `N`.

## References

* SGA 5, Exposé VII (the projective bundle formula).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Univ. Press, 1994, §3.4.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/Duality/LineIntegration.lean`
(`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_integrate_params`) and
`src/Lib/PadicComparison/Duality/GoodPairs.lean`
(`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_prod_projLine`).
-/

public section

open CategoryTheory Limits DirectSum

universe w w' w₁ w₂ v u v' u' v₁ u₁ v₂ u₂ uI uJ

namespace CategoryTheory.Abelian.TotalExt

section Bool

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {M : C}

/-- For the family of classes `1` (index `true`) and `η = θ false`, the Leray–Hirsch map at `S` is
bijective if and only if the line-formula map `(a, b) ↦ Φ(a) + Φ(b) · η` is. -/
theorem bijective_lerayHirsch_iff_bijective_lineMap
    {θ : Bool → TotalExt.{w'} (Φ.obj M) (Φ.obj M)} (hθ : θ true = mk₀ (𝟙 _)) (S : C) :
    Function.Bijective (lerayHirsch Φ θ S) ↔ Function.Bijective (lineMap Φ (θ false) S) := by
  classical
  -- the additive equivalence `w ↦ (w true, w false)`
  let e : (⨁ _ : Bool, TotalExt.{w} S M) ≃+ TotalExt.{w} S M × TotalExt.{w} S M :=
    { toFun x := (x true, x false)
      invFun p := DirectSum.of _ true p.1 + DirectSum.of _ false p.2
      left_inv x := DirectSum.ext fun i ↦ by cases i <;> simp [DirectSum.of_apply]
      right_inv p := by simp [DirectSum.of_apply]
      map_add' x y := by simp }
  -- `e` evaluates by its definition
  have he_apply (x : ⨁ _ : Bool, TotalExt.{w} S M) : e x = (x true, x false) := rfl
  have he : lerayHirsch Φ θ S = (lineMap Φ (θ false) S).comp e.toAddMonoidHom := by
    refine DirectSum.addHom_ext fun i x ↦ ?_
    cases i <;> simp [he_apply, lerayHirsch_of, hθ, DirectSum.of_apply]
  rw [he, AddMonoidHom.coe_comp]
  exact Function.Bijective.of_comp_iff _ e.bijective

end Bool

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

/-- Compatibility of `lerayHirsch` with `lineIntegrate`: if each summand map `g' i` intertwines
`lineMap P ηL N` and `lineMap Q ηF (Φ.obj N)` along `x ↦ comp (map Φ x) (θ i)`, then
`lerayHirsch Φ θ N` applied after componentwise `lineIntegrate hL` equals `lineIntegrate hF`
applied after `DirectSum.toAddMonoid g'`. -/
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
`lerayHirsch_lineIntegrate`, `lerayHirsch Φ θ N` applied after componentwise `lineBaseCoeff hL`
equals `lineBaseCoeff hF` applied after `DirectSum.toAddMonoid g'`. -/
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

/-- Descent of `IsFiniteLerayHirsch` via a finite-sum line retraction: assuming the line formulas
`hL`, `hF` hold at `N` and each `g' i` intertwines the line maps (`hg`), if
`∑ j ∈ t, r j (s j x) = P(x) · (ηL + P(ξL))` and `∑ j ∈ t, r' j (s' j y) = Q(y) · (ηF + Q(ξF))`,
with each `s' j` compatible with `lerayHirsch` and each `r' j` compatible with `lerayHirsch`
through `DirectSum.toAddMonoid g'`, then `IsFiniteLerayHirsch Φ θ N'` implies
`IsFiniteLerayHirsch Φ θ N`. -/
theorem isFiniteLerayHirsch_of_sum_lineRetract {J : Type uJ} (t : Finset J) {N N' : C}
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

/-- **Abstract Thom retraction for `IsFiniteLerayHirsch`.** Assuming the line formulas `hL`, `hF`
hold at `N` and each `g' i` intertwines the line maps (`hg`), if a single pair `(r, s)` and
`(r', s')` satisfies `r (s x) = P(x) · ηL` and `r' (s' y) = Q(y) · ηF`, with `s'` compatible with
`lerayHirsch` and `r'` compatible with `lerayHirsch` through `DirectSum.toAddMonoid g'`, then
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
  isFiniteLerayHirsch_of_sum_lineRetract Φ θ {()} hL hF g' hg
    (fun _ ↦ r) (fun _ ↦ s) (fun _ ↦ r') (fun _ ↦ s') 0 0
    (fun x ↦ by simpa using hrs x) (fun y ↦ by simpa using hrs' y)
    (fun _ _ ↦ hr) (fun _ _ ↦ hs) hN'

end LineRetract

end CategoryTheory.Abelian.TotalExt
