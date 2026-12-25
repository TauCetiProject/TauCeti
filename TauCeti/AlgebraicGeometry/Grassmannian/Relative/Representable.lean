/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Modules.Pullback.QuotientsFunctor
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import TauCeti.CategoryTheory.Subfunctor.Representable
import TauCeti.CategoryTheory.Subobject.Basic

/-!
# The Grassmannian functor and its representability

Let `E` be a sheaf of modules on a scheme `X` and `k` a natural number. The *Grassmannian functor*
of `E` sends a scheme `g : T ⟶ X` over `X` to the set of quotients of `g^* E` that are finite
locally free of constant rank `k`, up to isomorphism under `g^* E`. It is a subfunctor of the
functor `AlgebraicGeometry.Scheme.Modules.pullbackQuotientsFunctor` of all quotients of the
pullbacks of `E`. Both functors are contravariant in `T`, acting on a morphism `T' ⟶ T` over `X`
by pulling quotients on `T` back to `T'`.

If `E` is quasi-coherent, then the relative Grassmannian `G(k, E) ⟶ X` represents this functor.
A morphism `f : T ⟶ G(k, E)` over `X` corresponds to the quotient of `g^* E` that it classifies,
and the identity of `G(k, E)` corresponds to the universal quotient. No finiteness of `E` and no
hypothesis on `X` is needed.

The two directions of the correspondence for a fixed `T` are in
`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified`, and their compatibility with
pullback in `T` is in `TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianSubfunctor E k`: the Grassmannian functor.
* `AlgebraicGeometry.Scheme.Modules.grassmannianRepresentableBy E k`: for quasi-coherent `E`, the
  relative Grassmannian represents the Grassmannian functor.

## Main results

* `AlgebraicGeometry.Scheme.Modules.coe_grassmannianRepresentableBy_homEquiv`: a morphism to
  `G(k, E)` over `X` corresponds to the quotient that it classifies.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianRepresentableBy_homEquiv_symm_mk`: a quotient
  corresponds to its classifying morphism.
* `AlgebraicGeometry.Scheme.Modules.coe_grassmannianRepresentableBy_homEquiv_id`: the universal
  element is the class of the universal quotient.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.3 for
  the functor and Théorème 9.7.4 for its representability. There `k ≥ 1`.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) (k : ℕ)

/-- The **Grassmannian functor** of a sheaf of modules `E` on `X`, as a subfunctor of the functor of
quotients of the pullbacks of `E`. Its value at `g : T ⟶ X` is the set of classes of quotients
`g^* E ⟶ Q` with `Q` finite locally free of constant rank `k`. It is contravariant in `T`. -/
def grassmannianSubfunctor : Subfunctor (pullbackQuotientsFunctor E) where
  obj T := {x | ∃ (Q : FiniteLocallyFreeSheaf T.unop.left)
    (p : (pullback T.unop.hom).obj E ⟶ Q.obj) (_ : Epi p),
      (∀ t, Q.rank t = k) ∧ Subobject.mk p.op = x}
  map φ := by
    rintro _ ⟨Q, p, _, hk, rfl⟩
    exact ⟨⟨_, isFiniteLocallyFree_pullback φ.unop.left Q.property⟩,
      p.pullbackOfEq (Over.w φ.unop), inferInstance, by simp [hk], by simp⟩

variable {E k}

/-- An element of the Grassmannian functor is the class of a finite locally free quotient of
constant rank `k`. -/
theorem mem_grassmannianSubfunctor_obj_iff {T : (Over X)ᵒᵖ}
    {x : (pullbackQuotientsFunctor E).obj T} :
    x ∈ (grassmannianSubfunctor E k).obj T ↔ ∃ (Q : FiniteLocallyFreeSheaf T.unop.left)
      (p : (pullback T.unop.hom).obj E ⟶ Q.obj) (_ : Epi p),
      (∀ t, Q.rank t = k) ∧ Subobject.mk p.op = x :=
  .rfl

/-- The class of a finite locally free quotient lies in the Grassmannian functor if and only if the
quotient has constant rank `k`. -/
@[simp]
theorem Hom.mk_op_mem_grassmannianSubfunctor_obj_iff {T : (Over X)ᵒᵖ}
    {Q : FiniteLocallyFreeSheaf T.unop.left} (p : (pullback T.unop.hom).obj E ⟶ Q.obj) [Epi p] :
    Subobject.mk p.op ∈ (grassmannianSubfunctor E k).obj T ↔ ∀ t, Q.rank t = k := by
  rw [mem_grassmannianSubfunctor_obj_iff]
  refine ⟨?_, fun hk ↦ ⟨Q, p, inferInstance, hk, rfl⟩⟩
  rintro ⟨Q', p', _, hk, h⟩
  obtain ⟨e, -⟩ := (Subobject.mk_op_eq_mk_op_iff _ _).mp h
  rwa [← FiniteLocallyFreeSheaf.rank_eq_of_iso e]

variable [E.IsQuasicoherent]

/-- The element of the Grassmannian functor given by the quotient that `f` classifies. -/
private def classifiedElement {T : Over X} (f : T ⟶ Over.mk (grassmannianToBase E k)) :
    (grassmannianSubfunctor E k).toFunctor.obj (op T) :=
  ⟨Subobject.mk (T.hom.grassmannianClassifiedQuotientπ f.left (Over.w f)).op,
    (Hom.mk_op_mem_grassmannianSubfunctor_obj_iff _).mpr
      (T.hom.rank_grassmannianClassifiedQuotient f.left (Over.w f))⟩

/-- The class underlying `classifiedElement f` is that of the quotient that `f` classifies. -/
private theorem coe_classifiedElement {T : Over X} (f : T ⟶ Over.mk (grassmannianToBase E k)) :
    (classifiedElement f).val =
      Subobject.mk (T.hom.grassmannianClassifiedQuotientπ f.left (Over.w f)).op :=
  rfl

/-- The quotient classified by the morphism classifying `p` is isomorphic to `p`. -/
private theorem classifiedElement_homMk {T : Over X} {Q : FiniteLocallyFreeSheaf T.left}
    (p : (pullback T.hom).obj E ⟶ Q.obj) [Epi p] (hk : ∀ t, Q.rank t = k) :
    classifiedElement (Over.homMk (p.grassmannianClassifyingHom hk)
        (p.grassmannianClassifyingHom_toBase hk)) =
      ⟨Subobject.mk p.op, p.mk_op_mem_grassmannianSubfunctor_obj_iff.mpr hk⟩ := by
  rw [Subtype.ext_iff, coe_classifiedElement]
  exact (Subobject.mk_op_eq_mk_op_iff _ _).mpr
    ⟨p.grassmannianClassifiedQuotientIso hk,
      p.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom hk⟩

private theorem bijective_classifiedElement (T : Over X) :
    Function.Bijective (classifiedElement (E := E) (k := k) (T := T)) := by
  constructor
  · intro f f' h
    rw [Subtype.ext_iff, coe_classifiedElement, coe_classifiedElement] at h
    -- Isomorphic quotients have the same classifying morphism.
    have h' := (Hom.grassmannianClassifyingHom_eq_iff _
      (T.hom.rank_grassmannianClassifiedQuotient f.left (Over.w f)) _
      (T.hom.rank_grassmannianClassifiedQuotient f'.left (Over.w f'))).mpr
        ((Subobject.mk_op_eq_mk_op_iff _ _).mp h)
    simp only [Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ] at h'
    exact Over.OverMorphism.ext h'
  · rintro ⟨_, hx⟩
    obtain ⟨Q, p, _, hk, rfl⟩ := mem_grassmannianSubfunctor_obj_iff.mp hx
    exact ⟨_, classifiedElement_homMk p hk⟩

private theorem classifiedElement_comp {T T' : Over X} (h : T' ⟶ T)
    (f : T ⟶ Over.mk (grassmannianToBase E k)) :
    classifiedElement (h ≫ f) =
      (grassmannianSubfunctor E k).toFunctor.map h.op (classifiedElement f) := by
  rw [Subtype.ext_iff, Subfunctor.toFunctor_map_val, coe_classifiedElement, coe_classifiedElement,
    pullbackQuotientsFunctor_map_apply, pullbackQuotient_mk]
  exact (Subobject.mk_op_eq_mk_op_iff _ _).mpr
    ⟨T.hom.grassmannianClassifiedQuotientPullbackIso h.left (Over.w h) f.left (Over.w f)
      (Over.w (h ≫ f)) (Over.comp_left h f).symm, by simp⟩

variable (E k)

/-- **The relative Grassmannian represents the Grassmannian functor.** For a quasi-coherent sheaf
`E` on `X`, morphisms `T ⟶ G(k, E)` over `X` correspond, naturally in the `X`-scheme `g : T ⟶ X`,
to the finite locally free quotients of `g^* E` of constant rank `k`, up to isomorphism under
`g^* E`. A morphism corresponds to the quotient that it classifies
(`coe_grassmannianRepresentableBy_homEquiv`). -/
def grassmannianRepresentableBy :
    (grassmannianSubfunctor E k).toFunctor.RepresentableBy (Over.mk (grassmannianToBase E k)) where
  homEquiv := .ofBijective classifiedElement (bijective_classifiedElement _)
  homEquiv_comp h f := by
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, classifiedElement_comp]

instance : (grassmannianSubfunctor E k).toFunctor.IsRepresentable :=
  (grassmannianRepresentableBy E k).isRepresentable

variable {E k}

/-- The representation is given by `classifiedElement`. -/
private theorem grassmannianRepresentableBy_homEquiv {T : Over X}
    (f : T ⟶ Over.mk (grassmannianToBase E k)) :
    (grassmannianRepresentableBy E k).homEquiv f = classifiedElement f :=
  rfl

/-- A morphism to `G(k, E)` over `X` corresponds to the class of the quotient that it classifies. -/
-- Apply before `Subfunctor.toFunctor_obj` changes the type of the equivalence.
@[simp↓]
theorem coe_grassmannianRepresentableBy_homEquiv {T : Over X}
    (f : T ⟶ Over.mk (grassmannianToBase E k)) :
    ((grassmannianRepresentableBy E k).homEquiv f : (pullbackQuotientsFunctor E).obj (op T)) =
      Subobject.mk (T.hom.grassmannianClassifiedQuotientπ f.left (Over.w f)).op :=
  (congrArg Subtype.val (grassmannianRepresentableBy_homEquiv f)).trans (coe_classifiedElement f)

/-- The class of a finite locally free quotient `p` of constant rank `k` corresponds to the morphism
to `G(k, E)` classifying `p`. -/
-- Apply before `Subfunctor.toFunctor_obj` changes the type of the equivalence.
@[simp↓]
theorem Hom.grassmannianRepresentableBy_homEquiv_symm_mk {T : Over X}
    {Q : FiniteLocallyFreeSheaf T.left} (p : (pullback T.hom).obj E ⟶ Q.obj) [Epi p]
    (h : Subobject.mk p.op ∈ (grassmannianSubfunctor E k).obj (op T)) :
    (grassmannianRepresentableBy E k).homEquiv.symm ⟨Subobject.mk p.op, h⟩ =
      Over.homMk
        (p.grassmannianClassifyingHom (p.mk_op_mem_grassmannianSubfunctor_obj_iff.mp h))
        (p.grassmannianClassifyingHom_toBase _) := by
  rw [Equiv.symm_apply_eq, grassmannianRepresentableBy_homEquiv, classifiedElement_homMk]

variable (E k)

/-- **The universal element is the universal quotient.** The identity of `G(k, E)` corresponds to
the class of the universal quotient of `π^* E`, where `π : G(k, E) ⟶ X` is the structure
morphism. -/
theorem coe_grassmannianRepresentableBy_homEquiv_id :
    ((grassmannianRepresentableBy E k).homEquiv (𝟙 _) :
        (pullbackQuotientsFunctor E).obj (op (Over.mk (grassmannianToBase E k)))) =
      Subobject.mk (grassmannianUniversalQuotientπ E k).op := by
  rw [coe_grassmannianRepresentableBy_homEquiv]
  simp only [Over.mk_hom, Over.id_left, Over.mk_left, grassmannianUniversalQuotientπ]

end AlgebraicGeometry.Scheme.Modules
