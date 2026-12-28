/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Descent of target maps along clutching

The obstruction to descending the target maps along a scheme pushout identifying two markings,
or along a coequalizer identifying two markings of one curve, is exactly equality of their
evaluations. The descended map lies over the descended structure morphism to the base.

The lemmas concern the universal property of a given clutching diagram. Constructing the
clutched family of prestable curves is a separate geometric problem.

## References

* K. Behrend and Yu. Manin, *Stacks of stable maps and Gromov–Witten invariants*,
  Duke Math. J. 85 (1996), 1–60, Section 3.
* [GromovWitten, gluing marked maps](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/StableMaps/Pushout.lean).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.PrestableMap

universe u

variable {V S : Scheme.{u}} {q : V ⟶ S} {m n : ℕ}

section Pushout

variable (F : PrestableMap q m) (G : PrestableMap q n) (i : Fin m) (j : Fin n)
  (c : PushoutCocone (F.curve.marking i) (G.curve.marking j)) (hc : IsColimit c)

/-- The descended target map is compatible with the descended structure morphism. -/
@[simp, reassoc]
theorem pushout_desc_comp_base
    (w : F.curve.marking i ≫ F.map = G.curve.marking j ≫ G.map) :
    PushoutCocone.IsColimit.desc hc F.map G.map w ≫ q =
      PushoutCocone.IsColimit.desc hc F.curve.toBase G.curve.toBase (by simp) := by
  apply PushoutCocone.IsColimit.hom_ext hc
  · rw [← Category.assoc, PushoutCocone.IsColimit.inl_desc hc _ _ _, F.w]
    exact (PushoutCocone.IsColimit.inl_desc hc _ _ _).symm
  · rw [← Category.assoc, PushoutCocone.IsColimit.inr_desc hc _ _ _, G.w]
    exact (PushoutCocone.IsColimit.inr_desc hc _ _ _).symm

/-- Equality of the evaluations is equivalent to existence of a unique map extending both
source maps to the pushout. -/
theorem ev_eq_iff_existsUnique_pushout_map (hc : IsColimit c) :
    F.ev i = G.ev j ↔ ∃! f : c.pt ⟶ V, c.inl ≫ f = F.map ∧ c.inr ≫ f = G.map := by
  constructor
  · intro h
    exact ⟨PushoutCocone.IsColimit.desc hc F.map G.map
        (by simpa only [marking_comp_map] using h),
      ⟨PushoutCocone.IsColimit.inl_desc .., PushoutCocone.IsColimit.inr_desc ..⟩,
      fun g hg ↦ PushoutCocone.IsColimit.hom_ext hc (by simp [hg.1]) (by simp [hg.2])⟩
  · rintro ⟨f, ⟨hl, hr⟩, _⟩
    rw [← marking_comp_map, ← hl, ← Category.assoc, c.condition, Category.assoc, hr,
      marking_comp_map]

end Pushout

section Coequalizer

variable (F : PrestableMap q n) (i j : Fin n)
  (c : Cofork (F.curve.marking i) (F.curve.marking j)) (hc : IsColimit c)

/-- The descended target map is compatible with the descended structure morphism. -/
@[simp, reassoc]
theorem coequalizer_desc_comp_base
    (w : F.curve.marking i ≫ F.map = F.curve.marking j ≫ F.map) :
    Cofork.IsColimit.desc hc F.map w ≫ q =
      Cofork.IsColimit.desc hc F.curve.toBase (by simp) := by
  apply Cofork.IsColimit.hom_ext hc
  rw [← Category.assoc, Cofork.IsColimit.π_desc' hc _ _, F.w]
  exact (Cofork.IsColimit.π_desc' hc _ _).symm

/-- Equality of the evaluations is equivalent to existence of a unique map extending the
source map to the coequalizer. -/
theorem ev_eq_iff_existsUnique_coequalizer_map (hc : IsColimit c) :
    F.ev i = F.ev j ↔ ∃! f : c.pt ⟶ V, c.π ≫ f = F.map := by
  constructor
  · intro h
    exact Cofork.IsColimit.existsUnique hc F.map (by simpa only [marking_comp_map] using h)
  · rintro ⟨f, hf, _⟩
    rw [← marking_comp_map, ← hf, ← Category.assoc, c.condition, Category.assoc, hf,
      marking_comp_map]

end Coequalizer

end TauCeti.AlgebraicGeometry.PrestableMap
