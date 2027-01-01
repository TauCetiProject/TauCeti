/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack.Fiber
import TauCeti.CategoryTheory.Comma.Over.Post
import TauCeti.CategoryTheory.Sites.Descent.Precomposition

/-!
# The stack of `𝒢`-bundles on a scheme over a base

Let `X` be a scheme over `B` and let `𝒢` be a group scheme affine over `X`, for instance a smooth
affine model over a curve `X` of a reductive group over its function field; in the code it is
written `G`. The pseudofunctor `TauCeti.AlgebraicGeometry.principalBundleStack X G` sends a scheme
`T` over `B` to the groupoid of fppf torsors under the base change of `𝒢` to `T ×_B X`, that is the
`𝒢`-bundles on `T ×_B X`, and their isomorphisms; base change along `T' ⟶ T` is pullback of
torsors along `T' ×_B X ⟶ T ×_B X`. It is usually denoted `Bun_𝒢(X/B)`, or `Bun_𝒢` if `X` is a
fixed curve over a field `B`. It is a stack in groupoids for the fppf topology on schemes over
`B`, and nothing is assumed about `X`. Algebraicity, which needs further hypotheses such as `X`
proper and flat over `B` and `𝒢` smooth, is not treated here.

The stack is the restriction of the stack of torsors under `𝒢` on the big fppf site of `X`
(`TauCeti.GroupScheme.torsorPseudofunctor`) along the base change functor `T ↦ T ×_B X` from
schemes over `B` to schemes over `X`. This functor preserves fppf covers and pullbacks, so the
restriction is again a stack (`CategoryTheory.Pseudofunctor.isStack_comp`).

Over every `T` there is the trivial `𝒢`-bundle
(`TauCeti.AlgebraicGeometry.principalBundleStack.trivial`), whose automorphism group is the group
of sections of `𝒢` over `T ×_B X`
(`TauCeti.AlgebraicGeometry.principalBundleStack.autTrivialMulEquiv`). Base change takes the trivial
bundle to the trivial bundle (`TauCeti.AlgebraicGeometry.principalBundleStack.mapTrivialIso`), and
on automorphisms it restricts the sections along `T' ×_B X ⟶ T ×_B X`
(`TauCeti.AlgebraicGeometry.principalBundleStack.autTrivialMulEquiv_autMulEquivOfIso_mapAut`).
Up to isomorphism, the `𝒢`-bundles on `T ×_B X` are classified by the first cohomology
`H¹(T ×_B X, 𝒢)` of the sheaf of points of `𝒢` on the big fppf site of `T ×_B X`
(`TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass`), with the trivial bundle as base
point; a bundle is trivial if and only if it has a section
(`TauCeti.AlgebraicGeometry.principalBundleStack.nonempty_iso_trivial_iff_exists_section`), and
base change of bundles is restriction of classes
(`TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass_map`). These statements are the case
`W = T ×_B X` of those about the fibres of the stack of torsors over any `W` over `X`, in
`TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack.Fiber`.

## Main declarations

* `TauCeti.AlgebraicGeometry.principalBundleStack X G`: the stack of `𝒢`-bundles on `X`.
* `TauCeti.AlgebraicGeometry.principalBundleStack.isStack`: it is a stack for the fppf topology.
* `TauCeti.AlgebraicGeometry.principalBundleStack_obj`: its fibre over `T` is the groupoid of
  torsors under the base change of `𝒢` to `T ×_B X`.
* `TauCeti.AlgebraicGeometry.principalBundleStack.autTrivialMulEquiv`: the automorphism group of the
  trivial `𝒢`-bundle over `T` is the group of sections of `𝒢` over `T ×_B X`.
* `TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass`: the class of a `𝒢`-bundle in
  `H¹(T ×_B X, 𝒢)`, which classifies `𝒢`-bundles up to isomorphism
  (`TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass_eq_bundleClass_iff` and
  `TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass_surjective`).

## References

* Jochen Heinloth, *Uniformization of 𝒢-bundles*, Math. Ann. 347 (2010), 499–528, for `Bun_𝒢` of a
  smooth affine group scheme over a curve.
* [Stacks Project, Lemma 78.24.1 (044X)](https://stacks.math.columbia.edu/tag/044X), for the stack
  of torsors under a group scheme.
-/

public section

open CategoryTheory Limits Opposite
open scoped Bicategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {B : Scheme.{u}} (X : Over B) (G : Grp (Over X.left)) [IsAffineHom G.X.hom]

/-- **The stack `Bun_𝒢(X/B)` of `𝒢`-bundles** on a scheme `X` over `B`, for a group scheme `𝒢`
affine over `X`. Its fibre over a scheme `T` over `B` is the groupoid of torsors under the base
change of `𝒢` to `T ×_B X` for the fppf topology, and base change along `T' ⟶ T` is pullback of
torsors along `T' ×_B X ⟶ T ×_B X`. It is the restriction of the stack of torsors under `𝒢` on the
big fppf site of `X` along the base change functor `T ↦ T ×_B X`. -/
-- The body is exposed so that the fibre over `T` is, by definition, the groupoid of torsors under
-- the base change of `𝒢`, as `principalBundleStack_obj` states.
@[expose]
noncomputable def principalBundleStack : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (Over.pullback X.hom).op.toPseudofunctor.comp (GroupScheme.torsorPseudofunctor G)

/-- The fibre of `Bun_𝒢(X/B)` over `T` is the groupoid of fppf torsors under the base change of
`𝒢` along the projection `T ×_B X ⟶ X`. -/
@[simp]
lemma principalBundleStack_obj (T : Over B) :
    (principalBundleStack X G).obj (.mk (op T)) =
      Cat.of ((Scheme.fppfTopology.over (pullback T.hom X.hom)).torsorProperty
        ((Over.pullback (pullback.snd T.hom X.hom)).mapGrp.obj G)).FullSubcategory :=
  (rfl)

/-- Base change in `Bun_𝒢(X/B)` along `g : T' ⟶ T` is the pullback of the stack of torsors under
`𝒢` along the induced morphism `T' ×_B X ⟶ T ×_B X` of schemes over `X`. -/
@[simp]
lemma principalBundleStack_map_toFunctor {T T' : Over B} (g : T' ⟶ T) :
    ((principalBundleStack X G).map g.op.toLoc).toFunctor =
      ((GroupScheme.torsorPseudofunctor G).map ((Over.pullback X.hom).map g).op.toLoc).toFunctor :=
  (rfl)

namespace principalBundleStack

/-- **`Bun_𝒢(X/B)` is an fppf stack over `B`.** The base change functor `T ↦ T ×_B X` preserves
fppf covers and pullbacks, so the restriction along it of the stack of torsors under `𝒢` is a
stack. -/
instance isStack : (principalBundleStack X G).IsStack (Scheme.fppfTopology.over B) :=
  Pseudofunctor.isStack_comp _ (Scheme.fppfTopology.coverPreserving_overPullback X.hom)

/-- The fibres of `Bun_𝒢(X/B)` are groupoids. -/
instance isGroupoid_obj (T : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((principalBundleStack X G).obj T) :=
  inferInstanceAs (IsGroupoid ((GroupScheme.torsorPseudofunctor G).obj _))

/-! ### The trivial bundle and the classes of bundles

By definition the fibre of `Bun_𝒢(X/B)` over `T` is the fibre of the stack of torsors
`GroupScheme.torsorPseudofunctor G` over `T ×_B X`, and base change along `g` is its pullback along
the base change of `g` (`principalBundleStack_map_toFunctor`). So the declarations below are those
of `TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack.Fiber` for `T ×_B X`. The data are
abbreviations, to which the lemmas of that file apply. -/

/-- **The trivial `𝒢`-bundle** on `T ×_B X`, as an object of the fibre of `Bun_𝒢(X/B)` over `T`:
the trivial torsor `GroupScheme.torsorPseudofunctor.trivial` over `T ×_B X`. -/
noncomputable abbrev trivial (T : Over B) : (principalBundleStack X G).obj (.mk (op T)) :=
  GroupScheme.torsorPseudofunctor.trivial G ((Over.pullback X.hom).obj T)

/-- **The automorphisms of the trivial `𝒢`-bundle** on `T ×_B X` are the sections of `𝒢` over
`T ×_B X`, that is, the morphisms `T ×_B X ⟶ 𝒢` of schemes over `X`. A section `s` acts by right
multiplication with `s⁻¹`
(`GroupScheme.torsorPseudofunctor.autTrivialMulEquiv_symm_apply_asIso_hom`). -/
noncomputable abbrev autTrivialMulEquiv (T : Over B) :
    Aut (trivial X G T) ≃* ((Over.pullback X.hom).obj T ⟶ G.X) :=
  GroupScheme.torsorPseudofunctor.autTrivialMulEquiv G ((Over.pullback X.hom).obj T)

/-- **Base change of the trivial `𝒢`-bundle.** The base change along `g : T' ⟶ T` of the trivial
`𝒢`-bundle on `T ×_B X` is the trivial `𝒢`-bundle on `T' ×_B X`. It is described by
`GroupScheme.torsorPseudofunctor.mapTrivialIso_def`. -/
noncomputable abbrev mapTrivialIso {T T' : Over B} (g : T' ⟶ T) :
    ((principalBundleStack X G).map g.op.toLoc).toFunctor.obj (trivial X G T) ≅ trivial X G T' :=
  GroupScheme.torsorPseudofunctor.mapTrivialIso G ((Over.pullback X.hom).map g)

/-- **Base change of automorphisms of the trivial `𝒢`-bundle.** Under base change along
`g : T' ⟶ T`, with the base change of the trivial bundle identified with the trivial bundle by
`mapTrivialIso`, the automorphism given by a section `s` of `𝒢` over `T ×_B X` becomes the
automorphism given by its restriction to `T' ×_B X`. -/
theorem autTrivialMulEquiv_autMulEquivOfIso_mapAut {T T' : Over B} (g : T' ⟶ T)
    (φ : Aut (trivial X G T)) :
    autTrivialMulEquiv X G T'
        (Aut.autMulEquivOfIso (mapTrivialIso X G g) (Functor.mapAut _ _ φ)) =
      (Over.pullback X.hom).map g ≫ autTrivialMulEquiv X G T φ :=
  GroupScheme.torsorPseudofunctor.autTrivialMulEquiv_autMulEquivOfIso_mapAut G _ φ

/-- **The class of a `𝒢`-bundle** on `T ×_B X` in the first cohomology `H¹(T ×_B X, 𝒢)` of the
sheaf of points of `𝒢` on the big fppf site of `T ×_B X`: the class of its torsor of points.
It classifies `𝒢`-bundles up to isomorphism (`bundleClass_eq_bundleClass_iff` and
`bundleClass_surjective`), and the trivial bundle has the trivial class
(`GroupScheme.torsorPseudofunctor.torsorClass_trivial`). -/
noncomputable abbrev bundleClass {T : Over B} (P : (principalBundleStack X G).obj (.mk (op T))) :
    Sheaf.NonabelianH1 (((Scheme.fppfTopology.over X.left).uliftYonedaGrp.{u + 1}.obj G).over
      ((Over.pullback X.hom).obj T)) :=
  GroupScheme.torsorPseudofunctor.torsorClass G P

/-- **Isomorphism classes of `𝒢`-bundles are torsor classes.** Two `𝒢`-bundles on `T ×_B X` have
the same class in `H¹(T ×_B X, 𝒢)` if and only if they are isomorphic. -/
theorem bundleClass_eq_bundleClass_iff {T : Over B}
    {P Q : (principalBundleStack X G).obj (.mk (op T))} :
    bundleClass X G P = bundleClass X G Q ↔ Nonempty (P ≅ Q) :=
  GroupScheme.torsorPseudofunctor.torsorClass_eq_torsorClass_iff G

/-- **Every class in `H¹(T ×_B X, 𝒢)` is the class of a `𝒢`-bundle.** -/
theorem bundleClass_surjective (T : Over B) :
    Function.Surjective (bundleClass X G (T := T)) :=
  GroupScheme.torsorPseudofunctor.torsorClass_surjective G _

/-- A `𝒢`-bundle is trivial if and only if its class in `H¹(T ×_B X, 𝒢)` is trivial. -/
theorem bundleClass_eq_one_iff {T : Over B} (P : (principalBundleStack X G).obj (.mk (op T))) :
    bundleClass X G P = 1 ↔ Nonempty (P ≅ trivial X G T) :=
  GroupScheme.torsorPseudofunctor.torsorClass_eq_one_iff G P

/-- **Section criterion for triviality.** A `𝒢`-bundle on `T ×_B X` is isomorphic to the trivial
bundle if and only if the scheme underlying it has a section over `T ×_B X`. -/
theorem nonempty_iso_trivial_iff_exists_section {T : Over B}
    (P : (principalBundleStack X G).obj (.mk (op T))) :
    Nonempty (P ≅ trivial X G T) ↔
      ∃ s : pullback T.hom X.hom ⟶ P.obj.X.left, s ≫ P.obj.X.hom = 𝟙 (pullback T.hom X.hom) :=
  GroupScheme.torsorPseudofunctor.nonempty_iso_trivial_iff_exists_section G P

/-- A `𝒢`-bundle on `T ×_B X` has the trivial class in `H¹(T ×_B X, 𝒢)` if and only if the scheme
underlying it has a section over `T ×_B X`. -/
theorem bundleClass_eq_one_iff_exists_section {T : Over B}
    (P : (principalBundleStack X G).obj (.mk (op T))) :
    bundleClass X G P = 1 ↔
      ∃ s : pullback T.hom X.hom ⟶ P.obj.X.left, s ≫ P.obj.X.hom = 𝟙 (pullback T.hom X.hom) :=
  GroupScheme.torsorPseudofunctor.torsorClass_eq_one_iff_exists_section G P

/-- **Base change of `𝒢`-bundles is restriction of classes.** The class of the base change of a
`𝒢`-bundle along `g : T' ⟶ T` is the restriction of its class along `T' ×_B X ⟶ T ×_B X`. It is
tagged `simp↓`, so that it applies before `principalBundleStack_map_toFunctor` rewrites the base
change functor. -/
@[simp↓]
theorem bundleClass_map {T T' : Over B} (g : T' ⟶ T)
    (P : (principalBundleStack X G).obj (.mk (op T))) :
    bundleClass X G (((principalBundleStack X G).map g.op.toLoc).toFunctor.obj P) =
      Sheaf.NonabelianH1.restrict ((Scheme.fppfTopology.over X.left).over
        ((Over.pullback X.hom).obj T')) (Over.map ((Over.pullback X.hom).map g))
        (bundleClass X G P) :=
  GroupScheme.torsorPseudofunctor.torsorClass_map G _ P

end principalBundleStack

end TauCeti.AlgebraicGeometry
