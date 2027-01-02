/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Points of a pullback presented by a coproduct

When a pullback is a disjoint union of graphs of morphisms, a pair of points with connected
source and equal images in the base lies on a unique graph. For an arbitrary source, the pair lies
on the graphs indexed by a unique locally constant function.

## Main results

* `CategoryTheory.IsPullback.existsUnique_index_comp_eq_of_sigmaDesc`: for a pullback
  presented by a coproduct of graphs, a compatible pair of morphisms from a connected scheme
  factors through one graph, with unique index.
* `AlgebraicGeometry.Scheme.isPullback_sigmaDesc_iff`: a family `ρ a : P ⟶ P` of endomorphisms
  over `p : P ⟶ S` presents `P ×_S P` as the coproduct of its graphs, `∐_α P ≅ P ×_S P`, if and only
  if any two points of `P` with the same image in `S` differ by a unique locally constant function
  with values in `α`.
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

/-- **Simply transitive actions by a constant group, on points.** Let `ρ a : P ⟶ P` be a family of
endomorphisms over `p : P ⟶ S` indexed by `α`. The square with upper map `Sigma.desc ρ` from the
coproduct of copies of `P`, left map the codiagonal and lower and right maps `p` is cartesian, that
is `∐_α P ≅ P ×_S P` through `(a, t) ↦ (ρ a t, t)`, if and only if any two points `x`, `y` of `P`
with the same image in `S` differ by a unique locally constant function `f` with values in `α`:
on the fibre of `f` over `a`, the point `x` is `y` followed by `ρ a`. -/
theorem AlgebraicGeometry.Scheme.isPullback_sigmaDesc_iff {α : Type v} [Small.{u} α]
    {P S : Scheme.{u}} (p : P ⟶ S) (ρ : α → (P ⟶ P)) (hρ : ∀ a, ρ a ≫ p = p) :
    IsPullback (Sigma.desc ρ) (Sigma.desc fun _ : α ↦ 𝟙 P) p p ↔
      ∀ ⦃T : Scheme.{u}⦄ (x y : T ⟶ P), x ≫ p = y ≫ p →
        ∃! f : LocallyConstant T α, f.toSigma y ≫ Sigma.desc ρ = x := by
  have w : Sigma.desc ρ ≫ p = Sigma.desc (fun _ : α ↦ 𝟙 P) ≫ p :=
    Sigma.hom_ext _ _ fun a ↦ by simp [hρ]
  rw [IsPullback.iff_existsUnique w]
  refine forall_congr' fun T ↦ forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  -- Over `P` through `y`, the morphisms `q` with `q ≫ Sigma.desc (fun _ ↦ 𝟙 P) = y` are the
  -- morphisms to the coproduct of copies of `P`, that is, the locally constant functions on `T`.
  let e := sigmaConstOverHomEquiv (S := P) (ι := α) (Over.mk y)
  have he (r : Over.mk y ⟶ sigmaConstOver α) : (e r).toSigma y = r.left :=
    (sigmaConstOverHomEquiv_symm_apply_left (e r)).symm.trans
      (congrArg CommaMorphism.left (e.symm_apply_apply r))
  let r (q : T ⟶ ∐ fun _ : α ↦ P) (hq : q ≫ Sigma.desc (fun _ ↦ 𝟙 P) = y) :
      Over.mk y ⟶ sigmaConstOver α :=
    Over.homMk q (by rw [sigmaConstOver_hom]; exact hq)
  constructor
  · rintro ⟨q, ⟨hq₁, hq₂⟩, hu⟩
    have hr : (e (r q hq₂)).toSigma y = q := he _
    refine ⟨e (r q hq₂), (congrArg (· ≫ Sigma.desc ρ) hr).trans hq₁,
      fun g hg ↦ e.symm.injective ?_⟩
    rw [e.symm_apply_apply]
    have hg' : (e.symm g).left = g.toSigma y :=
      sigmaConstOverHomEquiv_symm_apply_left (S := P) (ι := α) (T := Over.mk y) g
    exact Over.OverMorphism.ext (hg'.trans (hu _ ⟨hg, g.toSigma_sigmaDesc y⟩))
  · rintro ⟨f, hf, hu⟩
    refine ⟨f.toSigma y, ⟨hf, f.toSigma_sigmaDesc y⟩, fun q ⟨hq₁, hq₂⟩ ↦ ?_⟩
    have hr : (e (r q hq₂)).toSigma y = q := he _
    exact hr.symm.trans (congrArg (fun g ↦ g.toSigma y)
      (hu _ ((congrArg (· ≫ Sigma.desc ρ) hr).trans hq₁)))
