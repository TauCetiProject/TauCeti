/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic
import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical

/-!
# Descent of invariants of a moduli problem

Let `(V, s)` be an object of `Ell/B` with a structure `s` of a moduli problem `P` which covers `P`
fppf-locally: every structure on every object of `Ell/B` is, on an fppf covering of its base, the
pull-back of `s` (`ModuliProblem.IsFppfLocallyPullback`). A morphism `u` from the base of `V` to a
scheme which agrees on any two lifts of the same structure descends to an invariant of `P`
(`ModuliProblem.descInvariant`). The invariant is natural (`ModuliProblem.descInvariant_naturality`)
and its value on `(V, s)` is `u` (`ModuliProblem.descInvariant_self`). It is the only one with these
properties, since two natural invariants of `P` are equal as soon as they agree on `(V, s)`
(`ModuliProblem.invariant_ext_of_isFppfLocallyPullback`).

Being fppf-locally a pull-back of `s` can be checked on an fppf covering
(`ModuliProblem.IsFppfLocallyPullback.of_cover`). The main source of covering structures is a
rigidifier: if `Q` is relatively representable, flat, surjective and locally of finite presentation,
and `V` represents the simultaneous problem `(P, Q)`, then the universal `P`-structure on `V` covers
`P` (`ModuliProblem.RelRepData.isFppfLocallyPullback_fst_homEquiv_id`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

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

/-- A morphism of moduli problems carries structures which are fppf-locally pull-backs of `s` to
structures which are fppf-locally pull-backs of the image of `s`. -/
theorem IsFppfLocallyPullback.map {P' : ModuliProblem B} (η : P ⟶ P') {X : EllObj B}
    {a : P.obj (op X)} (h : IsFppfLocallyPullback s a) :
    IsFppfLocallyPullback (η.app _ s) (η.app _ a) := by
  obtain ⟨𝒰, h𝒰⟩ := h
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := h𝒰 i
  exact ⟨k, by rw [← NatTrans.naturality_apply, hk, NatTrans.naturality_apply]⟩

/-- A structure is fppf-locally a pull-back of `s` if its pull-backs to the members of an fppf cover
of the base are. -/
theorem IsFppfLocallyPullback.of_cover {X : EllObj B} {a : P.obj (op X)}
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base)
    (h : ∀ i, IsFppfLocallyPullback s (P.map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a)) :
    IsFppfLocallyPullback s a := by
  choose 𝒱 h𝒱 using h
  refine ⟨𝒰.bind 𝒱, fun ⟨i, j⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := h𝒱 i j
  rw [← Functor.map_comp_apply, ← op_comp] at hk
  let q := (X.baseChangeFunctor.obj (Over.mk (𝒰.f i))).baseChangeFunctorHom
    (Over.mk ((𝒱 i).f j)) ≫ X.baseChangeFunctorHom (Over.mk (𝒰.f i))
  -- compared as schemes over `X.base`, so that the sources of the two morphisms need not agree
  -- syntactically
  have hq : Over.mk q.base = Over.mk ((𝒰.bind 𝒱).f ⟨i, j⟩) := by
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, EllObj.baseChangeFunctorHom_base]
    -- the component of `𝒰.bind 𝒱` is `(𝒱 i).f j ≫ 𝒰.f i` by definition; the codomain of
    -- `(𝒱 i).f j` is the base of a base change, which is `𝒰.X i` only by unfolding, so the two
    -- sides are compared by definition
    rfl
  rw [← hq]
  refine ⟨(EllObj.isoBaseChange q).inv ≫ k, ?_⟩
  rw [op_comp, Functor.map_comp_apply, hk, ← Functor.map_comp_apply, ← op_comp,
    EllObj.isoBaseChange_inv_comp]

namespace RelRepData

variable {Q : ModuliProblem B} (D : Q.RelRepData) (R : (P ⊗ Q).RepresentableBy V)

/-- **A rigidifier covers a moduli problem.** Let `Q` be relatively representable, flat, surjective
and locally of finite presentation over `Ell/B`, and let `V` represent the simultaneous problem
`(P, Q)`. Then every `P`-structure is fppf-locally a pull-back of the universal `P`-structure on
`V`: over the scheme of `Q`-structures on `X` it is classified by `RelRepData.rigidification`. -/
theorem isFppfLocallyPullback_fst_homEquiv_id (hf : D.HasProperty @Flat)
    (hl : D.HasProperty @LocallyOfFinitePresentation) (hs : D.HasProperty @Surjective)
    {X : EllObj B} (a : P.obj (op X)) : IsFppfLocallyPullback (R.homEquiv (𝟙 V)).1 a := by
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp hl X
  have := D.hasProperty_iff.mp hs X
  refine ⟨.singleton _ (D.rep X).hom.singleton_mem_fppfPrecoverage, fun _ ↦
    ⟨D.rigidification R a, ?_⟩⟩
  exact (map_fst_homEquiv_id R _).trans (congrArg Prod.fst (D.homEquiv_rigidification R a))

/-- Let `Q` be relatively representable, flat, surjective and locally of finite presentation over
`Ell/B`, and represented by `U`. Then every structure of a relatively representable moduli problem
`P` is fppf-locally a pull-back of the universal `P`-structure over the scheme `P_U`. -/
theorem isFppfLocallyPullback_universal {U : EllObj B} (RQ : Q.RepresentableBy U)
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (D' : P.RelRepData) {X : EllObj B} (a : P.obj (op X)) :
    IsFppfLocallyPullback (D'.universal U) a := by
  have h := D.isFppfLocallyPullback_fst_homEquiv_id (D'.tensorRepresentableBy RQ) hf hl hs a
  rwa [tensorRepresentableBy_homEquiv, op_id, Functor.map_id_apply] at h

end RelRepData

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
