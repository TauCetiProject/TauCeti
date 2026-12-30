/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant

/-!
# Points of a pullback presented by a coproduct

When a pullback is a disjoint union of graphs of morphisms, a pair of points with connected
source and equal images in the base lies on a unique graph.

## Main results

* `CategoryTheory.IsPullback.existsUnique_index_comp_eq_of_sigmaDesc`: for a pullback
  presented by a coproduct of graphs, a compatible pair of morphisms from a connected scheme
  factors through one graph, with unique index.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u v

namespace CategoryTheory.IsPullback

/-- Suppose the coproduct of the graphs of `a i : X ⟶ Y` is the pullback of `f` and `g`.
For a connected scheme `T` and morphisms `x : T ⟶ X` and `y : T ⟶ Y` agreeing over the base,
there is a unique `i` with `x ≫ a i = y`. -/
theorem existsUnique_index_comp_eq_of_sigmaDesc {ι : Type v} [Small.{u} ι]
    {T X Y Z : Scheme.{u}} [ConnectedSpace T] {f : X ⟶ Z} {g : Y ⟶ Z} {a : ι → (X ⟶ Y)}
    (h : IsPullback (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc a) f g)
    {x : T ⟶ X} {y : T ⟶ Y} (hxy : x ≫ f = y ≫ g) : ∃! i, x ≫ a i = y := by
  obtain ⟨l, hlx, hly⟩ := h.exists_lift x y hxy
  -- As a morphism over `X`, `l` maps the connected scheme `T` to one copy of `X`.
  have : ConnectedSpace (Over.mk x).left := inferInstanceAs (ConnectedSpace T)
  let l' : Over.mk x ⟶ sigmaConstOver ι := Over.homMk l (by rw [sigmaConstOver_hom]; exact hlx)
  obtain ⟨i, hi⟩ := exists_eq_comp_sigmaConstOverι_of_connectedSpace l'
  have hl : l = x ≫ Sigma.ι (fun _ : ι ↦ X) i := by
    have hleft : l'.left = _ := congr(($hi).left)
    rw [Over.comp_left, Over.mkIdTerminal_from_left, sigmaConstOverι_left] at hleft
    exact hleft
  have hi' : x ≫ a i = y := by simpa [hl, Category.assoc] using hly
  refine ⟨i, hi', fun j hj ↦ ?_⟩
  have heq : x ≫ Sigma.ι (fun _ : ι ↦ X) j = x ≫ Sigma.ι (fun _ : ι ↦ X) i :=
    h.hom_ext (by simp) (by simpa using hj.trans hi'.symm)
  by_contra hji
  exact (isEmpty_of_commSq_sigmaι_of_ne (g := fun _ : ι ↦ X) ⟨heq⟩ hji).false
    (Classical.arbitrary T)

end CategoryTheory.IsPullback
