/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.AffineScheme.BaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Basic
import TauCeti.CategoryTheory.Aut.Conjugation
import TauCeti.CategoryTheory.Endomorphism

/-!
# The fppf stack of bundles on all schemes

For a family `p : X ⟶ B` and an affine group scheme `G` over `X`, we extend
`TauCeti.AlgebraicGeometry.principalBundleStack` from schemes over `B` to all schemes
using `StackInGroupoids.sigmaOver`. A point over `A` consists of a map `a : A ⟶ B` and
a torsor under the pullback of `G` to `A ×[B] X`.

The inclusion of the fibre over `a` is fully faithful, so `bunG.autTrivialMulEquiv`
identifies automorphisms of the trivial bundle with sections of `G` over `A ×[B] X`.
For a constant group on a smooth projective geometrically connected curve over a field
`k`, this gives the group of `k`-points, finite when `k` is finite and the group has
finite type.
-/

public section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

variable {X B : Scheme.{u}} (p : X ⟶ B) (G : Grp (Over X)) [IsAffineHom G.X.hom]

/-- The stack of bundles on `X` under `G`. Over a scheme `S` an object is a map `S ⟶ B`
and a bundle on the corresponding base change of `X`. -/
-- The projection uses the description as a dependent sum.
@[expose]
noncomputable def bunG : AlgebraicGeometry.StackInGroupoids.{u} :=
  AlgebraicGeometry.StackInGroupoids.sigmaOver (principalBundleStack (Over.mk p) G)

/-- Over all schemes the bundle stack is the dependent sum over maps to the base. -/
@[simp]
lemma bunG_toSchPseudofunctor :
    (bunG p G).toSchPseudofunctor =
      Pseudofunctor.sigmaOver (principalBundleStack (Over.mk p) G) :=
  (rfl)

namespace bunG

open TauCeti.AlgebraicGeometry.StackInGroupoids

/-- The projection of the bundle stack to the base of the family. -/
noncomputable def toBase : (bunG p G).Hom (ofScheme B) :=
  -- bunG is the sigmaOver stack by definition, with the same projection to ofScheme B.
  sigmaOver.toBase (principalBundleStack (Over.mk p) G)

/-- The bundle stack projects to the base by the first projection of the dependent sum. -/
lemma toBase_def : toBase p G =
      Pseudofunctor.sigmaOver.fst.{u + 1} (principalBundleStack (Over.mk p) G) :=
  sigmaOver.toBase_def _

/-- The projection recovers the structure map of the test scheme. -/
@[simp]
lemma objEquiv_toBase_app_toFunctor_obj {S : Scheme.{u}}
    (x : (bunG p G).toSchPseudofunctor.obj (.mk (op S))) :
    ofScheme.objEquiv B S (((toBase p G).app (.mk (op S))).toFunctor.obj x) =
      Pseudofunctor.sigmaOver.Obj.base x := by
  rw [toBase_def, ← sigmaOver.toBase_def]
  -- The source and target agree by bunG_toSchPseudofunctor and ofScheme_toSchPseudofunctor.
  exact sigmaOver.objEquiv_toBase_app_toFunctor_obj (principalBundleStack (Over.mk p) G) x

open scoped MonObj

open Pseudofunctor.sigmaOver

variable {A : Scheme.{u}} (a : A ⟶ B)

/-- The point of the bundle stack over `a` given by the trivial torsor on `A ×[B] X`. -/
-- Expose the pair so that its fibre can be identified with the regular torsor.
@[expose]
noncomputable def trivial : (bunG p G).toSchPseudofunctor.obj (.mk (op A)) :=
  (Pseudofunctor.sigmaOver.ι (principalBundleStack (Over.mk p) G) a).obj
    (principalBundleStack.trivial (Over.mk p) G (Over.mk a))

/-- The trivial bundle lies over the given map to the base. -/
@[simp]
lemma trivial_base : Obj.base (trivial p G a) = a := rfl

/-- The fibre component of the trivial bundle is the trivial torsor on the base change. -/
@[simp]
lemma trivial_fiber :
    Obj.fiber (trivial p G a) =
      principalBundleStack.trivial (Over.mk p) G (Over.mk a) := rfl

/-- Automorphisms in the bundle stack of the trivial bundle over `a` are sections of
`G` over `A ×[B] X`. The inclusion of the fibre over `a` is fully faithful. -/
noncomputable def autTrivialMulEquiv :
    Aut (trivial p G a) ≃* ((Over.pullback p).obj (Over.mk a) ⟶ G.X) :=
  ((fullyFaithfulι (principalBundleStack (Over.mk p) G) a).autMulEquivOfFullyFaithful
    (principalBundleStack.trivial (Over.mk p) G (Over.mk a))).symm.trans
    (principalBundleStack.autTrivialMulEquiv (Over.mk p) G (Over.mk a))

/-- Including a torsor automorphism into the stack preserves its associated section. -/
lemma autTrivialMulEquiv_mapAut
    (σ : Aut (principalBundleStack.trivial (Over.mk p) G (Over.mk a))) :
    autTrivialMulEquiv p G a
        ((Pseudofunctor.sigmaOver.ι (principalBundleStack (Over.mk p) G) a).mapAut _ σ) =
      principalBundleStack.autTrivialMulEquiv (Over.mk p) G (Over.mk a) σ := by
  rw [← (fullyFaithfulι (principalBundleStack (Over.mk p) G) a).autMulEquivOfFullyFaithful_apply]
  exact congrArg (principalBundleStack.autTrivialMulEquiv (Over.mk p) G (Over.mk a))
    (MulEquiv.symm_apply_apply _ σ)

/-- The automorphism of the stack point attached to a section is the image of its
torsor automorphism under the inclusion of the fibre. -/
lemma autTrivialMulEquiv_symm_apply_asIso_hom (g : (Over.pullback p).obj (Over.mk a) ⟶ G.X) :
    ((autTrivialMulEquiv p G a).symm g).asIso.hom =
      (Pseudofunctor.sigmaOver.ι (principalBundleStack (Over.mk p) G) a).map
        ((principalBundleStack.autTrivialMulEquiv (Over.mk p) G (Over.mk a)).symm g).asIso.hom :=
  (rfl)

variable {A' : Scheme.{u}} (g : A' ⟶ A)

/-- Pullback along `g` takes the trivial bundle over `a` to the trivial bundle over `g ≫ a`. -/
noncomputable def mapTrivialIso :
    ((bunG p G).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (trivial p G a) ≅
      trivial p G (g ≫ a) :=
  -- Pullback in bunG is sigmaOver.map. Naturality moves it inside the fibre inclusion.
  (ιNatIso (principalBundleStack (Over.mk p) G) (lift g a)).symm.app
      (principalBundleStack.trivial (Over.mk p) G (Over.mk a)) ≪≫
    (Pseudofunctor.sigmaOver.ι (principalBundleStack (Over.mk p) G) (g ≫ a)).mapIso
      (principalBundleStack.mapTrivialIso (Over.mk p) G (lift g a))

/-- The pullback isomorphism is the one in the relative bundle stack transported
through the naturality isomorphism of the fibre inclusions. -/
lemma mapTrivialIso_def :
    mapTrivialIso p G a g =
      (ιNatIso (principalBundleStack (Over.mk p) G) (lift g a)).symm.app
          (principalBundleStack.trivial (Over.mk p) G (Over.mk a)) ≪≫
        (Pseudofunctor.sigmaOver.ι (principalBundleStack (Over.mk p) G) (g ≫ a)).mapIso
          (principalBundleStack.mapTrivialIso (Over.mk p) G (lift g a)) :=
  (rfl)

/-- Under the canonical identification of trivial bundles, pulling back an
automorphism restricts its section along the induced map of base changes. -/
theorem autTrivialMulEquiv_autMulEquivOfIso_mapAut (φ : Aut (trivial p G a)) :
    autTrivialMulEquiv p G (g ≫ a)
        (Aut.autMulEquivOfIso (mapTrivialIso p G a g) (Functor.mapAut _ _ φ)) =
      (Over.pullback p).map (lift g a) ≫ autTrivialMulEquiv p G a φ := by
  let F := principalBundleStack (Over.mk p) G
  let t := principalBundleStack.trivial (Over.mk p) G (Over.mk a)
  let e := principalBundleStack.mapTrivialIso (Over.mk p) G (lift g a)
  obtain ⟨ψ, rfl⟩ := ((fullyFaithfulι F a).autMulEquivOfFullyFaithful t).surjective φ
  have h := Functor.mapAut_eq_autMulEquivOfIso_app (ιNatIso F (lift g a)).symm t ψ
  rw [Functor.comp_mapAut, Functor.comp_mapAut] at h
  have h' := (Pseudofunctor.sigmaOver.ι F (g ≫ a)).mapAut_autMulEquivOfIso e
    ((pull F (lift g a)).mapAut t ψ)
  rw [h, ← MulEquiv.trans_apply, ← Aut.autMulEquivOfIso_trans] at h'
  rw [mapTrivialIso_def, Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply]
  -- Pullback in bunG is sigmaOver.map along the underlying arrow of lift g a.
  erw [← h', autTrivialMulEquiv_mapAut, autTrivialMulEquiv_mapAut]
  exact principalBundleStack.autTrivialMulEquiv_autMulEquivOfIso_mapAut
    (Over.mk p) G (lift g a) ψ

section Constant

open scoped CategoryTheory.Obj

variable (S : Over B) (H : Grp (Over B)) [IsAffineHom H.X.hom]

/-- Suppose `H` is affine over `B` and `S` is affine. If projection from `S ×[B] X` to
`S` induces an isomorphism on global functions, automorphisms of the trivial bundle
under the pullback of `H` are the `S`-points of `H`. -/
noncomputable def autTrivialMulEquivOfIsIsoAppTop [IsAffine S.left]
    (h : IsIso (Limits.pullback.fst S.hom p).appTop) :
    Aut (trivial p ((Over.pullback p).mapGrp.obj H) S.hom) ≃* (S ⟶ H.X) :=
  (autTrivialMulEquiv p ((Over.pullback p).mapGrp.obj H) S.hom).trans
    (MulEquiv.ofBijective (Over.pullback p).homMonoidHom
      (TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isAffineHom_of_isIso_appTop p
        (Y := S) (Y' := H.X) h)).symm

/-- An `S`-point acts through its pullback to `S ×[B] X`. -/
@[simp]
lemma autTrivialMulEquivOfIsIsoAppTop_symm_apply [IsAffine S.left]
    (h : IsIso (Limits.pullback.fst S.hom p).appTop) (g : S ⟶ H.X) :
    (autTrivialMulEquivOfIsIsoAppTop p S H h).symm g =
      (autTrivialMulEquiv p ((Over.pullback p).mapGrp.obj H) S.hom).symm
        ((Over.pullback p).map g) :=
  (rfl)

variable {k : Type u} [Field k]
  [UniversallyClosed p] [GeometricallyReduced p] [GeometricallyConnected p]
  (s : Spec (.of k) ⟶ B)

/-- Let `p` be universally closed, geometrically reduced and geometrically connected,
and let `H` be affine over `B`. The fibre of `p` at `s` then has global functions `k`,
so automorphisms of the trivial bundle under the pullback of `H` over `s` identify
with points of `H` above `s`. -/
noncomputable def autTrivialMulEquivOfBaseChange :
    Aut (trivial p ((Over.pullback p).mapGrp.obj H) s) ≃* (Over.mk s ⟶ H.X) := by
  have h := (Limits.pullback.fst s p).isIso_appTop_of_geometricallyReduced_of_geometricallyConnected
  have : IsAffine (Over.mk s).left := inferInstanceAs (IsAffine (Spec (.of k)))
  exact autTrivialMulEquivOfIsIsoAppTop p (Over.mk s) H h

/-- The section of the pulled back group giving a constant automorphism is the pullback
of the point of the original group. -/
@[simp]
lemma autTrivialMulEquivOfBaseChange_symm_apply (g : Over.mk s ⟶ H.X) :
    (autTrivialMulEquivOfBaseChange p H s).symm g =
      (autTrivialMulEquiv p ((Over.pullback p).mapGrp.obj H) s).symm
        ((Over.pullback p).map g) :=
  (rfl)

end Constant

/-- Let `p : X ⟶ B` be universally closed, geometrically reduced and geometrically
connected, and let `H` be an affine group scheme of finite type over `B`. For every
point `s` of `B` valued in a finite field, the trivial bundle under the pullback
of `H` to `X` has only finitely many automorphisms over `s`. -/
theorem finite_aut_trivial_of_baseChange {k : Type u} [Field k] [Finite k]
    [UniversallyClosed p] [GeometricallyReduced p] [GeometricallyConnected p]
    (H : Grp (Over B)) [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (s : Spec (.of k) ⟶ B) :
    Finite (Aut (trivial p ((Over.pullback p).mapGrp.obj H) s)) := by
  have := Scheme.Hom.finite_over_hom s H.X
  exact Finite.of_equiv _ (autTrivialMulEquivOfBaseChange p H s).symm.toEquiv

end bunG

end TauCeti.GroupScheme
