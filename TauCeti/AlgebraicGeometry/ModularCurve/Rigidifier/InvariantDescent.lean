/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical

/-!
# Descent of invariants from a rigidified elliptic family

Let `(V, s)` be an object of `Ell/B` with a structure `s` of a moduli problem `P` which covers `P`
fppf-locally: every structure on every object of `Ell/B` is, on an fppf covering of its base, the
pull-back of `s` (`ModuliProblem.IsFppfLocallyPullback`). A morphism `u` from the base of `V` to a
scheme which agrees on any two lifts of the same structure descends to an invariant of `P`
(`ModuliProblem.descInvariant`). The invariant is natural (`ModuliProblem.descInvariant_naturality`)
and its value on `(V, s)` is `u` (`ModuliProblem.descInvariant_self`). It is the only one with these
properties, since two natural invariants of `P` are equal as soon as they agree on `(V, s)`
(`ModuliProblem.invariant_ext_of_isFppfLocallyPullback`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B T : Scheme.{u}} {P : ModuliProblem B} {V : EllObj B} {s : P.obj (op V)}

variable (s) in
/-- A structure `a` on `X` is **fppf-locally a pull-back of `s`** if there is an fppf cover of the
base of `X` on each member of which the pull-back of `a` is the pull-back of `s` along a morphism
to `V`. -/
def IsFppfLocallyPullback {X : EllObj B} (a : P.obj (op X)) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base, ∀ i,
    ∃ k : X.baseChangeFunctor.obj (Over.mk (𝒰.f i)) ⟶ V,
      P.map k.op s = P.map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a

variable (s) in
/-- The defining property of a structure which is fppf-locally a pull-back of `s`. -/
theorem isFppfLocallyPullback_iff {X : EllObj B} (a : P.obj (op X)) :
    IsFppfLocallyPullback s a ↔
      ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base, ∀ i,
        ∃ k : X.baseChangeFunctor.obj (Over.mk (𝒰.f i)) ⟶ V,
          P.map k.op s = P.map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a :=
  Iff.rfl

section Descent

variable (u : V.base ⟶ T)
  (hu : ∀ {W : EllObj B} (k l : W ⟶ V), P.map k.op s = P.map l.op s → k.base ≫ u = l.base ≫ u)

include hu

private theorem comp_eq_of_lifts {X Y Z : EllObj B} {a : P.obj (op X)}
    (p : Y ⟶ X) (q : Z ⟶ X) (k : Y ⟶ V) (l : Z ⟶ V)
    (hk : P.map k.op s = P.map p.op a) (hl : P.map l.op s = P.map q.op a)
    {A : Scheme.{u}} (f : A ⟶ Y.base) (g : A ⟶ Z.base) (H : f ≫ p.base = g ≫ q.base) :
    f ≫ k.base ≫ u = g ≫ l.base ≫ u := by
  let v := Y.baseChangeFunctorHom (Over.mk f)
  have hb : g ≫ q.base = (v ≫ p).base := by
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base]
    exact H.symm
  let w := EllObj.Hom.lift q (v ≫ p) g hb
  have hw : w ≫ q = v ≫ p := EllObj.Hom.lift_comp _ _ _ _
  -- `v ≫ k` and `w ≫ l` pull `s` back to the pull-backs of `a` along `v ≫ p = w ≫ q`
  have hs : P.map (v ≫ k).op s = P.map (w ≫ l).op s := by
    simp only [op_comp, Functor.map_comp_apply, hk, hl]
    simp only [← Functor.map_comp_apply, ← op_comp, hw]
  have he := hu (v ≫ k) (w ≫ l) hs
  have hvb : v.base = f := EllObj.baseChangeFunctorHom_base _
  have hwb : w.base = g := EllObj.Hom.lift_base _ _ _ _
  rw [EllObj.comp_base, EllObj.comp_base, hvb, hwb] at he
  exact (Category.assoc f k.base u).symm.trans (he.trans (Category.assoc g l.base u))

private theorem existsUnique_lift_compatible {X : EllObj B} (a : P.obj (op X))
    (cover : IsFppfLocallyPullback s a) :
    ∃! t : X.base ⟶ T, ∀ {Y : EllObj B} (p : Y ⟶ X) (k : Y ⟶ V),
      P.map k.op s = P.map p.op a → p.base ≫ t = k.base ≫ u := by
  classical
  obtain ⟨𝒰, lifts⟩ := (isFppfLocallyPullback_iff s a).mp cover
  choose k hk using lifts
  let p (i : 𝒰.I₀) := X.baseChangeFunctorHom (Over.mk (𝒰.f i))
  have hp (i : 𝒰.I₀) : (p i).base = 𝒰.f i := EllObj.baseChangeFunctorHom_base _
  let m (i : 𝒰.I₀) : 𝒰.X i ⟶ T := (k i).base ≫ u
  have hm (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ m i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ m j :=
    comp_eq_of_lifts u hu (p i) (p j) (k i) (k j) (hk i) (hk j) _ _ (by
      rw [hp, hp]
      exact pullback.condition)
  let t := Precoverage.ZeroHypercover.glueMorphisms 𝒰 m hm
  have ht (i : 𝒰.I₀) : 𝒰.f i ≫ t = m i :=
    Precoverage.ZeroHypercover.f_glueMorphisms 𝒰 m hm i
  refine ⟨t, ?_, ?_⟩
  · intro Y f l hl
    apply Precoverage.ZeroHypercover.hom_ext (𝒰.pullback₁ f.base)
    intro i
    -- by definition of `pullback₁`, the pulled-back cover has the indices of `𝒰` and the first
    -- projections as components; the index type is dependent, so it is not rewritten by lemmas
    change 𝒰.I₀ at i
    change pullback.fst f.base (𝒰.f i) ≫ f.base ≫ t =
      pullback.fst f.base (𝒰.f i) ≫ l.base ≫ u
    rw [← Category.assoc, pullback.condition, Category.assoc, ht i]
    exact comp_eq_of_lifts u hu (p i) f (k i) l (hk i) hl _ _ (by
      rw [hp]
      exact pullback.condition.symm)
  · intro v hv
    apply Precoverage.ZeroHypercover.hom_ext 𝒰
    intro i
    rw [ht]
    rw [← hp]
    exact hv (p i) (k i) (hk i)

variable (cover : ∀ (X : EllObj B) (a : P.obj (op X)), IsFppfLocallyPullback s a)

/-- **Descent of an invariant.** Let `s` be a structure on `V` which covers the moduli problem
fppf-locally, and let `u` be a morphism from the base of `V` which agrees on any two lifts of the
same structure. Then `u` descends to an invariant of every structure. It is characterized by
`base_comp_descInvariant`. -/
noncomputable def descInvariant (X : EllObj B) (a : P.obj (op X)) : X.base ⟶ T :=
  (existsUnique_lift_compatible u hu a (cover X a)).choose

/-- The descended invariant is computed by any local lift: if `k : Y ⟶ V` pulls `s` back to the
pull-back of `a` along `p : Y ⟶ X`, then `p.base` followed by the invariant of `a` is `k.base`
followed by `u`. -/
theorem base_comp_descInvariant {X Y : EllObj B} {a : P.obj (op X)} (p : Y ⟶ X) (k : Y ⟶ V)
    (h : P.map k.op s = P.map p.op a) :
    p.base ≫ descInvariant u hu cover X a = k.base ≫ u :=
  (existsUnique_lift_compatible u hu a (cover X a)).choose_spec.1 p k h

/-- The descended invariant is natural: the invariant of a pull-back is the pull-back of the
invariant. -/
theorem descInvariant_naturality {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)) :
    p.base ≫ descInvariant u hu cover X a = descInvariant u hu cover W (P.map p.op a) := by
  apply (existsUnique_lift_compatible u hu _ (cover W (P.map p.op a))).unique _
    (base_comp_descInvariant u hu cover)
  intro Y f k hk
  rw [← Category.assoc, ← EllObj.comp_base]
  apply base_comp_descInvariant u hu cover (f ≫ p) k
  rw [hk, op_comp, Functor.map_comp_apply]

/-- The descended invariant of `s` itself is `u`. -/
@[simp]
theorem descInvariant_self : descInvariant u hu cover V s = u := by
  simpa only [EllObj.id_base, Category.id_comp] using
    base_comp_descInvariant u hu cover (a := s) (𝟙 V) (𝟙 V) rfl

end Descent

/-- Two scheme-valued natural invariants of a moduli problem are equal if they agree on a structure
`s` on `V` which covers the moduli problem fppf-locally. -/
theorem invariant_ext_of_isFppfLocallyPullback
    (cover : ∀ (X : EllObj B) (a : P.obj (op X)), IsFppfLocallyPullback s a)
    {t u : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ T)}
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)),
      p.base ≫ t X a = t W (P.map p.op a))
    (hu : ∀ {W X : EllObj B} (p : W ⟶ X) (a : P.obj (op X)),
      p.base ≫ u X a = u W (P.map p.op a))
    (e : t V s = u V s) : t = u := by
  -- `t V s` agrees on two lifts of the same structure, by naturality of `t`
  have hlift {W : EllObj B} (k l : W ⟶ V) (hkl : P.map k.op s = P.map l.op s) :
      k.base ≫ t V s = l.base ≫ t V s := by
    rw [ht, ht, hkl]
  funext X a
  apply (existsUnique_lift_compatible (t V s) hlift a (cover X a)).unique
  · intro Y p k hk
    rw [ht, ← hk, ← ht]
  · intro Y p k hk
    rw [hu, ← hk, ← hu, e]

end TauCeti.AlgebraicGeometry.ModuliProblem
