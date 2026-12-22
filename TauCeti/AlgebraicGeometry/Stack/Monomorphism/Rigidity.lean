/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Monomorphism
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Stack.Monomorphism
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Rigidity of monomorphisms of stacks in groupoids

Let `f : X ⟶ Y` be a monomorphism of stacks in groupoids, and let `p : Spec K ⟶ Y` be a point of
`Y` with values in a field `K` along which every object of `Y` is, fppf locally, a pullback. Then
either `X` is empty or `f` is an equivalence (Stacks, Lemma 100.11.4). This rigidity is what makes
residual gerbes unique: a one-point stack with a flat, locally finitely presented point has no
nonempty proper substack.

The proof has two steps. First, the base change `Spec K ×_Y X ⟶ Spec K` of `f` is a monomorphism
from an algebraic space to the spectrum of a field, so it is either empty or an equivalence
(`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isIso_of_mono_toSpec`). It is nonempty as soon
as `X` has an object over a nonempty scheme, since that object's image in `Y` is locally a pullback
of `p`. Second, when the base change is an equivalence, `p` factors through `f` up to isomorphism,
so `f` is locally essentially surjective; being fully faithful on fibres, it is then an
equivalence (`Hom.isFiberwiseEquiv_iff_isFiberwiseFullyFaithful_and_isLocallyEssSurj`).

The hypothesis on `p` is fppf-local essential surjectivity
(`CategoryTheory.Pseudofunctor.StrongTrans.IsLocallyEssSurj`). Stacks states the lemma for a
point `Spec K ⟶ Y` that is surjective, flat and locally of finite presentation; such a point is
locally essentially surjective, and that is all the argument uses. The hypothesis that `f` is a
monomorphism is needed: for a nontrivial group scheme `G` over `K`, flat and locally of finite
presentation, the point `Spec K ⟶ BG` given by the trivial torsor is locally essentially
surjective, since torsors are fppf-locally trivial, and it is not an equivalence.

## Main results

* `StackInGroupoids.Hom.isFiberwiseEquiv_iff_isFiberwiseFullyFaithful_and_isLocallyEssSurj`:
  a morphism of stacks in groupoids is a fiberwise equivalence exactly when it is fiberwise fully
  faithful and fppf-locally essentially surjective.
* `StackInGroupoids.Hom.IsMonomorphism.isFiberwiseEquiv_fst`: the base change
  `Spec K ×_Y X ⟶ Spec K` of a monomorphism to a field-valued point is a fiberwise equivalence as
  soon as it has an object over a nonempty scheme.
* `StackInGroupoids.Hom.IsMonomorphism.isFiberwiseEquiv_of_isLocallyEssSurj`: a monomorphism into
  a stack with a locally essentially surjective field-valued point, whose source has an object
  over a nonempty scheme, is a fiberwise equivalence.
* `StackInGroupoids.Hom.IsMonomorphism.isFiberwiseEquiv_or_isEmpty`: the same, as the dichotomy
  of Stacks, Lemma 100.11.4.

## References

* [Stacks Project, Lemma 100.11.4](https://stacks.math.columbia.edu/tag/06MQ)
* [Stacks Project, Lemma 67.10.8](https://stacks.math.columbia.edu/tag/06MG)
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.StrongTrans (IsLocallyEssSurj isLocallyEssSurj_of_essSurj
  isLocallyEssSurj_of_isLocallyEssSurj_fac isEquivalence_of_isLocallyEssSurj)

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom

open _root_.AlgebraicGeometry

universe u

variable {X Y : StackInGroupoids.{u}}

/-- A morphism of stacks in groupoids is a fiberwise equivalence exactly when it is fully faithful
on every fibre and locally essentially surjective for the fppf topology: an object of the target
which is locally in the essential image glues to an object in the essential image. -/
theorem isFiberwiseEquiv_iff_isFiberwiseFullyFaithful_and_isLocallyEssSurj (f : Hom X Y) :
    f.IsFiberwiseEquiv ↔
      f.IsFiberwiseFullyFaithful ∧ f.IsLocallyEssSurj Scheme.fppfTopology := by
  refine ⟨fun hf ↦ ⟨hf.isFiberwiseFullyFaithful, isLocallyEssSurj_of_essSurj f fun T ↦
    have := (isFiberwiseEquiv_iff f).1 hf T
    inferInstance⟩, fun ⟨hff, _⟩ ↦ (isFiberwiseEquiv_iff f).2 fun T ↦ ?_⟩
  refine isEquivalence_of_isLocallyEssSurj (J := Scheme.fppfTopology) f (fun U ↦ ?_) T
  have := ((isFiberwiseFullyFaithful_iff f).1 hff U).1
  have := ((isFiberwiseFullyFaithful_iff f).1 hff U).2
  exact .ofFullyFaithful _

namespace IsMonomorphism

variable {f : Hom X Y} {K : Type u} [Field K]

/-- **Base change of a monomorphism to a field-valued point.** For a monomorphism `f : X ⟶ Y` and
a point `p : Spec K ⟶ Y` with values in a field, the projection `Spec K ×_Y X ⟶ Spec K` is a
fiberwise equivalence as soon as `Spec K ×_Y X` has an object over a nonempty scheme: it is a
monomorphism from a nonempty algebraic space to `Spec K` (Stacks, Lemma 67.10.8). -/
theorem isFiberwiseEquiv_fst (hf : f.IsMonomorphism)
    (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {T : Scheme.{u}} [Nonempty T]
    (z : (twoFiberProduct p f).toSchPseudofunctor.obj (.mk (op T))) :
    IsFiberwiseEquiv (X := twoFiberProduct p f) (Stack.twoFiberProduct.fst.{u + 1, u} p f) := by
  obtain ⟨F, φ, α, hF, hφ, hα, hmono⟩ := (representableProperty_iff_forall_exists f).1
    ((isMonomorphism_iff_representableProperty f).1 hf) p
  have : Mono α.hom := hmono
  -- The object `z` gives a section of the algebraic space `F` over the nonempty scheme `T`.
  have := hφ (.mk (op T))
  have : IsIso α.hom := hF.isIso_of_mono_toSpec α.hom (CategoryTheory.yonedaEquiv.symm
    (ofSheaf.objEquiv F T ((φ.app (.mk (op T))).toFunctor.objPreimage z)))
  -- `(sheafToPresheaf _ _).map α` is `α.hom` by definition.
  have : IsIso ((sheafToPresheaf _ _).map α) := ‹IsIso α.hom›
  have : IsIso α := isIso_of_fully_faithful (sheafToPresheaf _ _) α
  -- The projection composed with the equivalence `φ` is induced by the isomorphism `α`.
  refine (isFiberwiseEquiv_iff _).2 fun S ↦ ?_
  have := hφ (.mk (op S))
  have : ((φ.app (.mk (op S))).toFunctor ⋙
      ((Stack.twoFiberProduct.fst.{u + 1, u} p f).app (.mk (op S))).toFunctor).IsEquivalence := by
    rw [← Cat.Hom.comp_toFunctor, ← Pseudofunctor.StrongTrans.comp_app, hα]
    exact isEquivalence_ofSheafMap_app α _
  exact Functor.isEquivalence_of_comp_left (φ.app (.mk (op S))).toFunctor _

/-- **Rigidity of monomorphisms** (Stacks, Lemma 100.11.4). Let `f : X ⟶ Y` be a monomorphism of
stacks in groupoids and `p : Spec K ⟶ Y` a point with values in a field `K` which is locally
essentially surjective for the fppf topology. If `X` has an object over a nonempty scheme, then `f`
is a fiberwise equivalence. -/
theorem isFiberwiseEquiv_of_isLocallyEssSurj (hf : f.IsMonomorphism)
    (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    [p.IsLocallyEssSurj Scheme.fppfTopology] {T : Scheme.{u}} [Nonempty T]
    (x : X.toSchPseudofunctor.obj (.mk (op T))) : f.IsFiberwiseEquiv := by
  -- The image of `x` is, along some member `g : V ⟶ T` with `V` nonempty of an fppf covering,
  -- isomorphic to a pullback of `p`; this is an object of `Spec K ×_Y X` over `V`.
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨R, hR, hlift⟩ := IsLocallyEssSurj.exists_covering_lift (η := p)
    (J := Scheme.fppfTopology) ((f.app (.mk (op T))).toFunctor.obj x)
  obtain ⟨V, g, hg, v, -⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
  have : Nonempty V := ⟨v⟩
  obtain ⟨z, ⟨e⟩⟩ := hlift g hg
  have hfst := hf.isFiberwiseEquiv_fst p (T := V)
    ⟨z, (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x,
      e ≪≫ (f.naturalityObjIso g.op.toLoc x).symm⟩
  -- So `fst ≫ p ≅ snd ≫ f` is locally essentially surjective, and hence so is `f`.
  have : (Stack.twoFiberProduct.fst.{u + 1, u} p f).IsLocallyEssSurj Scheme.fppfTopology :=
    isLocallyEssSurj_of_essSurj _ fun U ↦ ((isFiberwiseEquiv_iff _).1 hfst U).essSurj
  have : f.IsLocallyEssSurj Scheme.fppfTopology :=
    isLocallyEssSurj_of_isLocallyEssSurj_fac (Stack.twoFiberProduct.iso.{u + 1, u} p f).symm
  exact (isFiberwiseEquiv_iff_isFiberwiseFullyFaithful_and_isLocallyEssSurj f).2
    ⟨hf.isFiberwiseFullyFaithful, inferInstance⟩

/-- **Rigidity of monomorphisms**, as a dichotomy (Stacks, Lemma 100.11.4). Let `f : X ⟶ Y` be a
monomorphism of stacks in groupoids, where `Y` has a point `Spec K ⟶ Y` with values in a field
which is locally essentially surjective for the fppf topology. Then either `f` is a fiberwise
equivalence or its source is empty: `X` has no object over any nonempty scheme. -/
theorem isFiberwiseEquiv_or_isEmpty (hf : f.IsMonomorphism)
    (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    [p.IsLocallyEssSurj Scheme.fppfTopology] :
    f.IsFiberwiseEquiv ∨
      ∀ (T : Scheme.{u}) [Nonempty T], IsEmpty (X.toSchPseudofunctor.obj (.mk (op T))) := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  simp only [not_forall, not_isEmpty_iff] at h
  obtain ⟨T, _, ⟨x⟩⟩ := h
  exact hf.isFiberwiseEquiv_of_isLocallyEssSurj p x

end IsMonomorphism

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
