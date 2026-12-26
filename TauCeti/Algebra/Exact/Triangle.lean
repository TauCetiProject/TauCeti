/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

import Mathlib.Algebra.FiveLemma

/-!
# Exact triangles: vanishing middle terms and bijectivity chases

In a sequence `M --r--> N --g--> Q --δ--> M --r--> N`, exact at `N`, at `Q` and at `M`, the middle
term `Q` vanishes exactly when `r` is bijective (`Function.Exact.subsingleton_iff_bijective`): if
`Q = 0`, exactness at `M` and at `N` makes `r` injective and surjective, and conversely an element
of `Q` has a boundary `δ q` killed by `r`, hence zero, so it is the image `g a = g (r b) = 0`.

The main case is `N = M`: an exact triangle `M --r--> M --g--> Q --δ--> M`, such as the long exact
homology sequence of a short exact sequence `0 → C --r--> C → C ⧸ r C → 0` of differential
modules, or of `0 → K → C --r--> C → 0` read from the other side. When `r` is multiplication by a
scalar `c`, `Function.Exact.subsingleton_iff_bijective_smul` states this for `c • ·` directly.

For two exact triangles `B → W → I → B` (`a, b, c`) and `I → P → K → I` (`d, e, f`) meeting at an
additive group `I`, `Function.Exact.bijective_of_two_triangles` shows that if `d ∘ b : W → P` is
bijective then `c ∘ f : K → B` is bijective (adapted from
`New.Variety.TotalH.bijective_of_two_triangles` in
`src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean` of `grh-lean`,
https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC).

For a map of exact triangles of additive groups, `Function.Exact.bijective_of_exact_triangle` is
two-out-of-three: if the vertical maps are bijective at two vertices, so is the one at the third.
-/

public section

namespace Function.Exact

variable {M N Q : Type*} [AddGroup M] [AddZeroClass N] [Zero Q] {r : M →+ N} {g : N → Q}
  {δ : Q → M}

/-- **The middle term of a five-term exact sequence vanishes exactly when the outer map is
bijective.** For a sequence `M --r--> N --g--> Q --δ--> M --r--> N`, exact at `N`, at `Q` and at
`M`, the term `Q` is trivial exactly when `r` is bijective. -/
theorem subsingleton_iff_bijective (h₁ : Exact r g) (h₂ : Exact g δ) (h₃ : Exact δ r) :
    Subsingleton Q ↔ Bijective r := by
  have hg : g 0 = 0 := by simpa using h₁.apply_apply_eq_zero 0
  have hδ : δ 0 = 0 := by simpa [hg] using h₂.apply_apply_eq_zero 0
  refine ⟨fun _ ↦ ⟨(injective_iff_map_eq_zero r).mpr fun a ha ↦ ?_, fun a ↦ ?_⟩,
    fun ⟨hinj, hsurj⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨q, rfl⟩ := (h₃ a).mp ha
    rw [Subsingleton.elim q 0, hδ]
  · exact (h₁ a).mp (Subsingleton.elim _ _)
  · -- Every element `q` of `Q` is zero: `r (δ q) = 0` gives `δ q = 0`, so `q = g a` with
    -- `a = r b`, and `g (r b) = 0`.
    suffices ∀ q : Q, q = 0 by rw [this x, this y]
    intro q
    obtain ⟨a, rfl⟩ := (h₂ q).mp (hinj (by rw [h₃.apply_apply_eq_zero, map_zero]))
    obtain ⟨b, rfl⟩ := hsurj a
    exact h₁.apply_apply_eq_zero b

/-- **The middle term of an exact triangle of a scalar multiplication vanishes exactly when the
scalar acts bijectively.** For an exact triangle `M --c•--> M --g--> Q --δ--> M`, the term `Q` is
trivial exactly when `c • ·` is bijective on `M`. This is
`Function.Exact.subsingleton_iff_bijective` for `r = c • ·`. -/
theorem subsingleton_iff_bijective_smul {R : Type*} [DistribSMul R M] {c : R} {g : M → Q}
    (h₁ : Exact (c • · : M → M) g) (h₂ : Exact g δ) (h₃ : Exact δ (c • · : M → M)) :
    Subsingleton Q ↔ Bijective (c • · : M → M) := by
  have hc : ⇑(DistribSMul.toAddMonoidHom M c) = (c • · : M → M) :=
    funext (DistribSMul.toAddMonoidHom_apply _ c)
  rw [← hc] at h₁ h₃ ⊢
  exact h₁.subsingleton_iff_bijective h₂ h₃

/-- **Two exact triangles meeting at an additive group.** If two exact triangles
`B → W → I → B` (`a, b, c`) and `I → P → K → I` (`d, e, f`) meet at `I` and the composite
`d ∘ b : W → P` is bijective, then `c ∘ f : K → B` is bijective. -/
theorem bijective_of_two_triangles {K P I W B : Type*} [AddMonoid K] [AddZeroClass P]
    [AddGroup I] [AddZeroClass W] [AddZeroClass B] {a : B → W} {b : W →+ I} {c : I →+ B}
    {d : I →+ P} {e : P → K} {f : K →+ I} (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hca : Function.Exact c a) (hde : Function.Exact d e) (hef : Function.Exact e f)
    (hfd : Function.Exact f d) (h_bij : Function.Bijective (d.comp b)) :
    Function.Bijective (c.comp f) := by
  obtain ⟨h_inj, h_surj⟩ := h_bij
  have h_e_zero : ∀ p, e p = 0 := h_surj.forall.mpr fun w ↦ hde.apply_apply_eq_zero (b w)
  have h_zero (w : W) (hw : d (b w) = 0) : w = 0 := h_inj (hw.trans (map_zero (d.comp b)).symm)
  have h_d_neg (y : K) : d (-(f y)) = 0 := by
    calc d (-(f y)) = d (-(f y)) + d (f y) := by rw [hfd.apply_apply_eq_zero y, add_zero]
      _ = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · simp only [AddMonoidHom.comp_apply] at hxy
    have hsub : c (f x - f y) = 0 := by
      rw [sub_eq_add_neg, map_add, hxy, ← map_add, add_neg_cancel, map_zero]
    obtain ⟨w, hw⟩ := (hbc (f x - f y)).mp hsub
    obtain rfl : w = 0 := h_zero w (by
      rw [hw, sub_eq_add_neg, map_add, hfd.apply_apply_eq_zero x, h_d_neg y, add_zero])
    have hfxy : f x = f y := sub_eq_zero.mp (by rw [← hw, map_zero])
    obtain ⟨z, hz⟩ := (hfd (-(f y))).mp (h_d_neg y)
    have h_f_zero {u : K} (hu : f u = 0) : u = 0 := by
      obtain ⟨p, rfl⟩ := (hef u).mp hu
      exact h_e_zero p
    have hyz : y + z = 0 := h_f_zero (by rw [map_add, hz, add_neg_cancel])
    have hzx : z + x = 0 := h_f_zero (by rw [map_add, hz, hfxy, neg_add_cancel])
    calc x = 0 + x := (zero_add x).symm
      _ = (y + z) + x := by rw [hyz]
      _ = y + (z + x) := add_assoc y z x
      _ = y := by rw [hzx, add_zero]
  · obtain ⟨r, rfl⟩ := (hca y).mp (h_zero (a y) (by rw [hab.apply_apply_eq_zero y, map_zero]))
    obtain ⟨w, hw⟩ := h_surj (d r)
    have hdr : d (r - b w) = 0 := by
      rw [sub_eq_add_neg, map_add, ← hw, AddMonoidHom.comp_apply, ← map_add, add_neg_cancel,
        map_zero]
    obtain ⟨x, hx⟩ := (hfd (r - b w)).mp hdr
    refine ⟨x, ?_⟩
    calc (c.comp f) x = c (f x) := AddMonoidHom.comp_apply c f x
      _ = c (r - b w) := by rw [hx]
      _ = c (r - b w) + c (b w) := by rw [hbc.apply_apply_eq_zero w, add_zero]
      _ = c r := by rw [← map_add, sub_add_cancel]

/-- **Two-out-of-three for a map of exact triangles of additive groups.** Given a map
`(i₁, i₂, i₃)` from an exact triangle `A₁ → A₂ → A₃ → A₁` (`f, g, h`) to an exact triangle
`B₁ → B₂ → B₃ → B₁` (`f', g', h'`), if `i₁` and `i₂` are bijective, then `i₃` is bijective. The
other two cases follow by rotating the triangles. -/
theorem bijective_of_exact_triangle {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [AddGroup A₁] [AddGroup A₂]
    [AddGroup A₃] [AddGroup B₁] [AddGroup B₂] [AddGroup B₃] {f : A₁ →+ A₂} {g : A₂ →+ A₃}
    {h : A₃ →+ A₁} {f' : B₁ →+ B₂} {g' : B₂ →+ B₃} {h' : B₃ →+ B₁} (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hhf : Function.Exact h f) (hfg' : Function.Exact f' g')
    (hgh' : Function.Exact g' h') (hhf' : Function.Exact h' f') {i₁ : A₁ →+ B₁} {i₂ : A₂ →+ B₂}
    {i₃ : A₃ →+ B₃} (hf : f'.comp i₁ = i₂.comp f) (hg : g'.comp i₂ = i₃.comp g)
    (hh : h'.comp i₃ = i₁.comp h) (h₁ : Function.Bijective i₁) (h₂ : Function.Bijective i₂) :
    Function.Bijective i₃ :=
  -- The five lemma for `A₁ → A₂ → A₃ → A₁ → A₂`.
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective f g h f f' g' h' f'
    i₁ i₂ i₃ i₁ i₂ hf hg hh hf hfg hgh hhf hfg' hgh' hhf' h₁.2 h₂ h₁ h₂.1

end Function.Exact
