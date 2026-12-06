/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Five-term exact sequences with a vanishing middle term

In a sequence `M --r--> N --g--> Q --δ--> M --r--> N`, exact at `N`, at `Q` and at `M`, the middle
term `Q` vanishes exactly when `r` is bijective (`Function.Exact.subsingleton_iff_bijective`): if
`Q = 0`, exactness at `M` and at `N` makes `r` injective and surjective, and conversely an element
of `Q` has a boundary `δ q` killed by `r`, hence zero, so it is the image `g a = g (r b) = 0`.

The main case is `N = M`: an exact triangle `M --r--> M --g--> Q --δ--> M`, such as the long exact
homology sequence of a short exact sequence `0 → C --r--> C → C ⧸ r C → 0` of differential
modules, or of `0 → K → C --r--> C → 0` read from the other side. When `r` is multiplication by a
scalar `c`, `Function.Exact.subsingleton_iff_bijective_smul` states this for `c • ·` directly.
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

end Function.Exact
