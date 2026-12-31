/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.RestrictedYoneda
public import TauCeti.CategoryTheory.Action.Basic
import TauCeti.CategoryTheory.Sites.JointlySurjective

/-!
# Presheaves of equivariant maps

A functor `F` from a category to `G`-sets gives a presheaf of maps to each `G`-set.
The finite continuous site uses `F = ContAction.toAction G` and the smooth site uses
`F = (Action.isSmooth G).ι`. Restriction is precomposition with `F.map`. If covering sieves are
jointly surjective on underlying sets and pairs of points with equal images lift to pullbacks,
compatible maps glue uniquely. Equivariance of the glued map can be checked on the cover.

## Main declarations

* `Functor.isSheaf_restrictedYoneda_obj` gives descent under the two conditions above.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {G : Type*} [Monoid G] (F : C ⥤ Action (Type u) G)

/-- Equivariant maps glue on sieves jointly surjective on points if pairs of points
with equal images lift to pullbacks. -/
theorem isSheaf_restrictedYoneda_obj [HasPullbacks C] {J : GrothendieckTopology C}
    (cover : ∀ {S : C} {R : Sieve S}, R ∈ J S →
      ∀ s : (F.obj S).V, ∃ (T : C) (f : T ⟶ S), R f ∧ s ∈ Set.range (F.map f).hom)
    (lift : ∀ {S T U : C} (f : T ⟶ S) (k : U ⟶ S) (t : (F.obj T).V) (v : (F.obj U).V),
      (F.map f).hom t = (F.map k).hom v → ∃ p : (F.obj (pullback f k)).V,
        (F.map (pullback.fst f k)).hom p = t ∧ (F.map (pullback.snd f k)).hom p = v)
    (X : Action (Type u) G) :
    Presheaf.IsSheaf J ((Presheaf.restrictedYoneda F).obj X) := by
  -- This is one descent step: the same unique glued function supplies equivariance,
  -- the restriction equations and uniqueness of the equivariant map.
  rw [isSheaf_iff_isSheaf_of_type]
  intro S R hR x hx
  obtain ⟨y, hy, unique⟩ := Types.existsUnique_gluing_of_jointlySurjective
    (F := F ⋙ Action.forget (Type u) G) (R := R.arrows) (M := X.V) (cover hR)
    (fun f k _ _ t v h ↦ lift f k t v h)
    (fun f hf t ↦ Action.homEquivMulActionHom (Y := X) (x f hf) t) (by
      intro T U f k hf hk p
      have := congr(Action.homEquivMulActionHom (X := F.obj (pullback f k)) (Y := X)
        $(hx (pullback.fst f k) (pullback.snd f k) hf hk pullback.condition) p)
      simpa using this)
  let e := Action.homEquivMulActionHom (X := F.obj S) (Y := X)
  refine ⟨e.symm ⟨y, fun g s ↦ ?_⟩, fun T f hf ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨T, f, hf, t, ht⟩ := cover hR s
    have value (a : (F.obj T).V) :
        y ((F.map f).hom a) = Action.homEquivMulActionHom (Y := X) (x f hf) a :=
      hy T f hf a
    have eq := map_smul (F.map f).toMulActionHom g t
    rw [Action.Hom.toMulActionHom_apply, Action.Hom.toMulActionHom_apply] at eq
    rw [← ht, value t, ← eq, value (g • t)]
    exact (Action.homEquivMulActionHom (Y := X) (x f hf)).map_smul g t
  · apply (Action.homEquivMulActionHom (X := F.obj T) (Y := X)).injective
    refine MulActionHom.ext fun t ↦ ?_
    simpa [e] using! hy T f hf t
  · have eq : (fun s ↦ e b s) = y := by
      apply unique
      intro T f hf t
      have := congr(Action.homEquivMulActionHom (X := F.obj T) (Y := X) $(hb f hf) t)
      simpa [e] using this
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact MulActionHom.ext fun s ↦ congrFun eq s

end CategoryTheory.Functor
