/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total

/-!
# Line integration on total Ext groups

Let `Φ : C ⥤ D` be an exact functor between abelian categories and
`η : TotalExt (Φ.obj M) (Φ.obj M)` a total Ext class (e.g., the first Chern class of the
tautological bundle over `ℙ¹`). For `S : C`, the *line-formula map*
`lineMap Φ η S : TotalExt S M × TotalExt S M →+ TotalExt (Φ.obj S) (Φ.obj M)` sends `(a, b)`
to `Φ(a) + Φ(b) · η`. When `lineMap Φ η S` is bijective (the abstract projective line formula),
every class decomposes uniquely as `Φ(a) + Φ(b) · η`; extracting `b` defines *line integration*
`lineIntegrate`, and extracting `a` defines `lineBaseCoeff`.

## Main definitions

* `lineMap`: `(a, b) ↦ Φ(a) + Φ(b) · η`.
* `lineEquiv`: the additive equivalence from bijective `lineMap`.
* `lineIntegrate`, `lineBaseCoeff`: projections sending `Φ(a) + Φ(b) · η` to `b` and `a`.

## Main results

* `lineMap_apply`, `comp_lineMap`: evaluation and Yoneda-precomposition naturality of `lineMap`.
* `lineEquiv_apply`, `lineEquiv_symm_apply`: characterization of `lineEquiv` and its inverse.
* `map_lineBaseCoeff_add_comp_lineIntegrate`: `Φ(lineBaseCoeff h x) + Φ(lineIntegrate h x) · η = x`.
* `lineIntegrate_add_comp`, `lineBaseCoeff_add_comp`, `lineIntegrate_map`,
  `lineIntegrate_comp_right`, `lineBaseCoeff_map`, `lineBaseCoeff_comp_right`: evaluation on base
  and `η`-classes.
* `lineIntegrate_comp_add_map`, `lineBaseCoeff_comp_add_map`: formulas for `Φ(y) · (η + Φ(ξ))`.
* `lineIntegrate_naturality`, `lineBaseCoeff_naturality`, `lineIntegrate_comp_left`,
  `lineBaseCoeff_comp_left`: naturality under maps intertwining `lineMap` and under Yoneda
  precomposition.

## References

* SGA 5, Exposé VII (the projective bundle formula).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Univ. Press, 1994, §3.4.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/LineIntegration.lean` (`HasLineFormula.integrate`,
`HasLineFormula.integrate_naturality`, `HasLineFormula.integrate_mul_cupClass`).
-/

public section

open CategoryTheory Limits

universe w w' w₁ w₁' v u v' u' v₁ u₁ v₁' u₁'

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {S S' M : C} (η : TotalExt.{w'} (Φ.obj M) (Φ.obj M))

/-- The line-formula map sending `(a, b)` to `Φ(a) + Φ(b) · η`. -/
noncomputable def lineMap (S : C) :
    TotalExt.{w} S M × TotalExt.{w} S M →+ TotalExt.{w'} (Φ.obj S) (Φ.obj M) :=
  (map Φ).coprod ((comp.flip η).comp (map Φ))

@[simp]
theorem lineMap_apply (p : TotalExt.{w} S M × TotalExt.{w} S M) :
    lineMap Φ η S p = map Φ p.fst + comp (map Φ p.snd) η := by
  simp [lineMap]

/-- Yoneda precomposition by `Φ(u)` intertwines `lineMap` on the source. -/
theorem comp_lineMap (u : TotalExt.{w} S' S) (p : TotalExt.{w} S M × TotalExt.{w} S M) :
    comp (map Φ u) (lineMap Φ η S p) = lineMap Φ η S' (comp u p.fst, comp u p.snd) := by
  simp only [lineMap_apply, map_add, ← map_comp, ← comp_assoc]

variable {Φ η}

/-- When `lineMap Φ η S` is bijective, it promotes to an additive equivalence. -/
noncomputable def lineEquiv (h : Function.Bijective (lineMap Φ η S)) :
    TotalExt.{w} S M × TotalExt.{w} S M ≃+ TotalExt.{w'} (Φ.obj S) (Φ.obj M) :=
  AddEquiv.ofBijective (lineMap Φ η S) h

@[simp]
theorem lineEquiv_apply (h : Function.Bijective (lineMap Φ η S))
    (p : TotalExt.{w} S M × TotalExt.{w} S M) :
    lineEquiv h p = lineMap Φ η S p := by
  simp [lineEquiv]

/-- Integration along a line: the additive map sending `Φ(a) + Φ(b) · η` to `b`. -/
noncomputable def lineIntegrate (h : Function.Bijective (lineMap Φ η S)) :
    TotalExt.{w'} (Φ.obj S) (Φ.obj M) →+ TotalExt.{w} S M :=
  (AddMonoidHom.snd _ _).comp (lineEquiv h).symm.toAddMonoidHom

/-- The base coefficient along a line: the additive map sending `Φ(a) + Φ(b) · η` to `a`. -/
noncomputable def lineBaseCoeff (h : Function.Bijective (lineMap Φ η S)) :
    TotalExt.{w'} (Φ.obj S) (Φ.obj M) →+ TotalExt.{w} S M :=
  (AddMonoidHom.fst _ _).comp (lineEquiv h).symm.toAddMonoidHom

@[simp]
theorem lineEquiv_symm_apply (h : Function.Bijective (lineMap Φ η S))
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    (lineEquiv h).symm x = (lineBaseCoeff h x, lineIntegrate h x) := by
  simp [lineBaseCoeff, lineIntegrate]

/-- Every class `x` decomposes as `Φ(lineBaseCoeff h x) + Φ(lineIntegrate h x) · η`. -/
theorem map_lineBaseCoeff_add_comp_lineIntegrate (h : Function.Bijective (lineMap Φ η S))
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    map Φ (lineBaseCoeff h x) + comp (map Φ (lineIntegrate h x)) η = x := by
  simpa only [lineEquiv_apply, lineEquiv_symm_apply, lineMap_apply] using
    (lineEquiv h).apply_symm_apply x

@[simp]
theorem lineIntegrate_add_comp (h : Function.Bijective (lineMap Φ η S)) (a b : TotalExt.{w} S M) :
    lineIntegrate h (map Φ a + comp (map Φ b) η) = b := by
  simpa only [lineEquiv_apply, lineEquiv_symm_apply, lineMap_apply] using
    congrArg _root_.Prod.snd ((lineEquiv h).symm_apply_apply (a, b))

@[simp]
theorem lineBaseCoeff_add_comp (h : Function.Bijective (lineMap Φ η S)) (a b : TotalExt.{w} S M) :
    lineBaseCoeff h (map Φ a + comp (map Φ b) η) = a := by
  simpa only [lineEquiv_apply, lineEquiv_symm_apply, lineMap_apply] using
    congrArg _root_.Prod.fst ((lineEquiv h).symm_apply_apply (a, b))

@[simp]
theorem lineIntegrate_map (h : Function.Bijective (lineMap Φ η S)) (a : TotalExt.{w} S M) :
    lineIntegrate h (map Φ a) = 0 := by
  simpa only [map_zero, AddMonoidHom.zero_apply, add_zero] using lineIntegrate_add_comp h a 0

@[simp]
theorem lineIntegrate_comp_right (h : Function.Bijective (lineMap Φ η S)) (b : TotalExt.{w} S M) :
    lineIntegrate h (comp (map Φ b) η) = b := by
  simpa only [map_zero, zero_add] using lineIntegrate_add_comp h 0 b

@[simp]
theorem lineBaseCoeff_map (h : Function.Bijective (lineMap Φ η S)) (a : TotalExt.{w} S M) :
    lineBaseCoeff h (map Φ a) = a := by
  simpa only [map_zero, AddMonoidHom.zero_apply, add_zero] using lineBaseCoeff_add_comp h a 0

@[simp]
theorem lineBaseCoeff_comp_right (h : Function.Bijective (lineMap Φ η S)) (b : TotalExt.{w} S M) :
    lineBaseCoeff h (comp (map Φ b) η) = 0 := by
  simpa only [map_zero, zero_add] using lineBaseCoeff_add_comp h 0 b

/-- The integral of `Φ(y) · (η + Φ(ξ))` is `y`, for any base classes `y` and `ξ`. -/
theorem lineIntegrate_comp_add_map (h : Function.Bijective (lineMap Φ η S))
    (y : TotalExt.{w} S M) (ξ : TotalExt.{w} M M) :
    lineIntegrate h (comp (map Φ y) (η + map Φ ξ)) = y := by
  rw [map_add, add_comm, ← map_comp, lineIntegrate_add_comp]

/-- The base coefficient of `Φ(y) · (η + Φ(ξ))` is `y · ξ`, for any base classes `y` and `ξ`. -/
theorem lineBaseCoeff_comp_add_map (h : Function.Bijective (lineMap Φ η S))
    (y : TotalExt.{w} S M) (ξ : TotalExt.{w} M M) :
    lineBaseCoeff h (comp (map Φ y) (η + map Φ ξ)) = comp y ξ := by
  rw [map_add, add_comm, ← map_comp, lineBaseCoeff_add_comp]

section Naturality

variable {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [HasExt.{w₁} C']
  {D' : Type u₁'} [Category.{v₁'} D'] [Abelian D'] [HasExt.{w₁'} D']
  {Φ' : C' ⥤ D'} [Φ'.Additive] [PreservesFiniteLimits Φ'] [PreservesFiniteColimits Φ']
  {T M' : C'} {η' : TotalExt.{w₁'} (Φ'.obj M') (Φ'.obj M')}

/-- **Naturality of line integration.** Maps `(f, f')` intertwining `lineMap` intertwine
`lineIntegrate`. -/
theorem lineIntegrate_naturality (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ' η' T)) {f : TotalExt.{w} S M → TotalExt.{w₁} T M'}
    {f' : TotalExt.{w'} (Φ.obj S) (Φ.obj M) → TotalExt.{w₁'} (Φ'.obj T) (Φ'.obj M')}
    (hf : ∀ a b, f' (map Φ a + comp (map Φ b) η) = map Φ' (f a) + comp (map Φ' (f b)) η')
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    f (lineIntegrate h x) = lineIntegrate h' (f' x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h.surjective x
  rw [lineMap_apply, hf a b, lineIntegrate_add_comp, lineIntegrate_add_comp]

/-- **Naturality of the base coefficient.** Maps `(f, f')` intertwining `lineMap` intertwine
`lineBaseCoeff`. -/
theorem lineBaseCoeff_naturality (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ' η' T)) {f : TotalExt.{w} S M → TotalExt.{w₁} T M'}
    {f' : TotalExt.{w'} (Φ.obj S) (Φ.obj M) → TotalExt.{w₁'} (Φ'.obj T) (Φ'.obj M')}
    (hf : ∀ a b, f' (map Φ a + comp (map Φ b) η) = map Φ' (f a) + comp (map Φ' (f b)) η')
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    f (lineBaseCoeff h x) = lineBaseCoeff h' (f' x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h.surjective x
  rw [lineMap_apply, hf a b, lineBaseCoeff_add_comp, lineBaseCoeff_add_comp]

end Naturality

/-- Line integration commutes with Yoneda precomposition by a base class `u`. -/
theorem lineIntegrate_comp_left (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ η S')) (u : TotalExt.{w} S' S)
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    comp u (lineIntegrate h x) = lineIntegrate h' (comp (map Φ u) x) :=
  lineIntegrate_naturality h h' (fun a b ↦ comp_lineMap Φ η u (a, b)) x

/-- The base coefficient commutes with Yoneda precomposition by a base class `u`. -/
theorem lineBaseCoeff_comp_left (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ η S')) (u : TotalExt.{w} S' S)
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    comp u (lineBaseCoeff h x) = lineBaseCoeff h' (comp (map Φ u) x) :=
  lineBaseCoeff_naturality h h' (fun a b ↦ comp_lineMap Φ η u (a, b)) x

end CategoryTheory.Abelian.TotalExt
