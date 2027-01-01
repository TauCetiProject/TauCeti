/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Connecting
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.QuasiSection
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Homomorphisms to the direct image of a group scheme

Let `i : Z ⟶ S` be a morphism of schemes, `G` a group scheme over `S` and `P` a group scheme over
`Z`. A homomorphism `q : G ×_S Z ⟶ P` of group schemes over `Z` gives a homomorphism of sheaves of
groups `G ⟶ i_* P` on the big site of `S`, for any subcanonical topology: a point `x : T ⟶ G` goes
to the composite `T ×_S Z ⟶ G ×_S Z ⟶ P`.

Suppose that `i` is universally closed and universally injective, for instance a closed immersion,
that `G` is smooth over `S` and that `q` is a surjection onto an unramified group scheme locally of
finite type, for instance an étale one. Then `G ⟶ i_* P` is locally surjective for the étale
topology, although `P` lives only over `Z`. So the subgroup of points of `G` whose restriction to
`Z` lies in the kernel of `q` is the kernel of a surjection of étale sheaves of groups. When this
subgroup is represented by a group scheme `N`, this is an exact sequence
`1 ⟶ N ⟶ G ⟶ i_* P ⟶ 1`, and nonabelian cohomology applies to it
(`CategoryTheory.Sheaf.IsGroupExtension`).

## Main declarations

* `CategoryTheory.Grp.toBigPushforward`: the homomorphism `G ⟶ i_* P`. It is natural in `G`
  (`CategoryTheory.Grp.uliftYonedaGrp_map_comp_toBigPushforward`) and in `P`
  (`CategoryTheory.Grp.toBigPushforward_comp`).
* `CategoryTheory.Grp.isLocallySurjective_toBigPushforward`: its local surjectivity for the étale
  topology.
* `CategoryTheory.Grp.isGroupExtension_toBigPushforward`: the exact sequence
  `1 ⟶ N ⟶ G ⟶ i_* P ⟶ 1`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Corollaire 17.16.3, for the étale local
  sections of a smooth surjective morphism.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory Opposite GrothendieckTopology
open scoped CategoryTheory.Obj MonObj

universe w u

namespace CategoryTheory.Grp

noncomputable section

variable {S Z : Scheme.{u}} (G : Grp (Over S)) (J : GrothendieckTopology Scheme.{u})
  [J.Subcanonical] (i : Z ⟶ S) {P : Grp (Over Z)}

/-- The homomorphism of sheaves of groups `h_G ⟶ i_* h_P` attached to a morphism of schemes
`i : Z ⟶ S`, a group scheme `G` over `S` and a homomorphism `q : G ×_S Z ⟶ P` of group schemes over
`Z`. It sends a point `x : T ⟶ G` to the composite of `q` with the base change
`T ×_S Z ⟶ G ×_S Z` of `x` (`uliftYonedaGrpObjEquiv_toBigPushforward_hom_app`). Both sheaves of
points are lifted to the universe `max u w`, in the form required by `uliftYonedaGrpMap`. -/
def toBigPushforward (q : (Over.pullback i).mapGrp.obj G ⟶ P) :
    (J.over S).uliftYonedaGrp.{max w u}.obj G ⟶
      (i.bigPushforward J GrpCat.{max u w}).obj ((J.over Z).uliftYonedaGrp.{max w u}.obj P) :=
  (J.over S).uliftYonedaGrpMap.{w} (J.over Z) (Over.pullback i) G ≫
    (i.bigPushforward J GrpCat.{max u w}).map ((J.over Z).uliftYonedaGrp.map q)

/-- The homomorphism `toBigPushforward` is the action of base change along `i` on points
(`uliftYonedaGrpMap`), followed by the direct image of the homomorphism of sheaves given by `q`. -/
theorem toBigPushforward_def (q : (Over.pullback i).mapGrp.obj G ⟶ P) :
    toBigPushforward.{w} G J i q =
      (J.over S).uliftYonedaGrpMap.{w} (J.over Z) (Over.pullback i) G ≫
        (i.bigPushforward J GrpCat.{max u w}).map ((J.over Z).uliftYonedaGrp.map q) :=
  (rfl)

variable {G} in
/-- The homomorphism `toBigPushforward` is natural in the group scheme over `S`: precomposing
`H.toBigPushforward J i q` with a homomorphism `φ : G ⟶ H` replaces `q` by its composite with the
base change of `φ` along `i`. -/
@[reassoc (attr := simp)]
theorem uliftYonedaGrp_map_comp_toBigPushforward {H : Grp (Over S)} (φ : G ⟶ H)
    (q : (Over.pullback i).mapGrp.obj H ⟶ P) :
    (J.over S).uliftYonedaGrp.{max w u}.map φ ≫ toBigPushforward.{w} H J i q =
      toBigPushforward.{w} G J i ((Over.pullback i).mapGrp.map φ ≫ q) := by
  rw [toBigPushforward_def, toBigPushforward_def, uliftYonedaGrpMap_naturality_assoc,
    Functor.map_comp, Functor.map_comp]

/-- The homomorphism `toBigPushforward` is natural in the group scheme over `Z`: for a composite
`q ≫ r` it is the one for `q` followed by the direct image of the homomorphism of sheaves given by
`r`. -/
@[reassoc]
theorem toBigPushforward_comp {Q : Grp (Over Z)} (q : (Over.pullback i).mapGrp.obj G ⟶ P)
    (r : P ⟶ Q) :
    toBigPushforward.{w} G J i (q ≫ r) = toBigPushforward.{w} G J i q ≫
      (i.bigPushforward J GrpCat.{max u w}).map ((J.over Z).uliftYonedaGrp.map r) := by
  rw [toBigPushforward_def, toBigPushforward_def, Functor.map_comp, Functor.map_comp,
    Category.assoc]

/-- On points, `G.toBigPushforward J i q` is base change along `i` followed by `q`. -/
@[simp]
theorem uliftYonedaGrpObjEquiv_toBigPushforward_hom_app (q : (Over.pullback i).mapGrp.obj G ⟶ P)
    (T : (Over S)ᵒᵖ) (x : ((J.over S).uliftYonedaGrp.{max w u}.obj G).obj.obj T) :
    uliftYonedaGrpObjEquiv (J := J.over Z) P (op ((Over.pullback i).obj T.unop))
        ((G.toBigPushforward J i q).hom.app T x) =
      (Over.pullback i).map (uliftYonedaGrpObjEquiv G T x) ≫ q.hom.hom :=
  -- By definition (`toBigPushforward_def`) the left side applies the two factors in turn, and the
  -- section of `i_* h_P` over `T` given by the second is its section of `h_P` over `T ×_S Z`.
  (uliftYonedaGrpObjEquiv_map_hom_app (J := J.over Z) q _ _).trans
    (congrArg (· ≫ q.hom.hom) (uliftYonedaGrpObjEquiv_uliftYonedaGrpMap_hom_app
      (J.over S) (J.over Z) (Over.pullback i) G T x))

/-- A point of `G` is in the kernel of `G.toBigPushforward J i q` exactly when `q` kills its base
change along `i`. -/
theorem toBigPushforward_hom_app_eq_one_iff (q : (Over.pullback i).mapGrp.obj G ⟶ P)
    (T : (Over S)ᵒᵖ) (x : ((J.over S).uliftYonedaGrp.{max w u}.obj G).obj.obj T) :
    (G.toBigPushforward J i q).hom.app T x = 1 ↔
      (Over.pullback i).map (uliftYonedaGrpObjEquiv G T x) ≫ q.hom.hom = 1 := by
  rw [← G.uliftYonedaGrpObjEquiv_toBigPushforward_hom_app J i q T x]
  exact (map_eq_one_iff _ (uliftYonedaGrpObjEquiv (J := J.over Z) P _).injective).symm

/-- **Points of a quotient of the base change lift étale locally.** Let `i : Z ⟶ S` be
universally closed and universally injective, for instance a closed immersion. Let `G` be a smooth
group scheme over `S` and `q : G ×_S Z ⟶ P` a surjective homomorphism to an unramified group scheme
over `Z`, locally of finite type. Then `G ⟶ i_* P` is a locally surjective homomorphism of sheaves
on the big étale site of `S`. -/
theorem isLocallySurjective_toBigPushforward [UniversallyClosed i] [UniversallyInjective i]
    [Smooth G.X.hom] [FormallyUnramified P.X.hom] [LocallyOfFiniteType P.X.hom]
    (q : (Over.pullback i).mapGrp.obj G ⟶ P) [Surjective q.hom.hom.left] :
    Sheaf.IsLocallySurjective (toBigPushforward.{w} G Scheme.etaleTopology i q) := by
  -- `((Over.pullback i).mapGrp.obj G).X` is `(Over.pullback i).obj G.X` by definition. The lifting
  -- theorem takes `q` in the second form, and its instance `Surjective` must be found in that form.
  let q' : (Over.pullback i).obj G.X ⟶ P.X := q.hom.hom
  have : Surjective q'.left := ‹Surjective q.hom.hom.left›
  refine ⟨fun {T} y ↦ ?_⟩
  obtain ⟨T', g, σ, hg, hgs, h⟩ := Smooth.exists_etale_surjective_pullback_map_comp_eq i q'
    (uliftYonedaGrpObjEquiv (J := Scheme.etaleTopology.over Z) P (op ((Over.pullback i).obj T)) y)
  refine (Scheme.etaleTopology.over S).superset_covering ?_
    (Scheme.generate_singleton_mem_etaleTopology_over g)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  refine ⟨(uliftYonedaGrpObjEquiv G (op T')).symm σ, ?_⟩
  refine (uliftYonedaGrpObjEquiv (J := Scheme.etaleTopology.over Z) P
    (op ((Over.pullback i).obj T'))).injective ?_
  refine (G.uliftYonedaGrpObjEquiv_toBigPushforward_hom_app _ i q (op T') _).trans ?_
  rw [MulEquiv.apply_symm_apply]
  -- Restriction along `g` in `i_* h_P` is by definition restriction along the base change of `g`
  -- in `h_P`.
  exact h.trans (uliftYonedaGrpObjEquiv_map (J := Scheme.etaleTopology.over Z) P
    ((Over.pullback i).map g).op y).symm

/-- Let `i : Z ⟶ S` be universally closed and universally injective, for instance a closed
immersion. Let `G` be a smooth group scheme over `S` and `q : G ×_S Z ⟶ P` a surjective homomorphism
to an unramified group scheme over `Z`, locally of finite type. If the points of a subgroup scheme
`N` of `G` are the points of `G` whose restriction to `Z` is killed by `q`, then
`1 ⟶ N ⟶ G ⟶ i_* P ⟶ 1` is an exact sequence of sheaves of groups on the big étale site of `S`. -/
theorem isGroupExtension_toBigPushforward [UniversallyClosed i] [UniversallyInjective i]
    [Smooth G.X.hom] [FormallyUnramified P.X.hom] [LocallyOfFiniteType P.X.hom]
    (q : (Over.pullback i).mapGrp.obj G ⟶ P) [Surjective q.hom.hom.left]
    {N : Grp (Over S)} (j : N ⟶ G) [Mono j]
    (hj : ∀ {T : Over S} (x : T ⟶ G.X),
      (∃ y, y ≫ j.hom.hom = x) ↔ (Over.pullback i).map x ≫ q.hom.hom = 1) :
    Sheaf.IsGroupExtension ((Scheme.etaleTopology.over S).uliftYonedaGrp.{max w u}.map j)
      (G.toBigPushforward Scheme.etaleTopology i q) where
  injective T x y hxy := (uliftYonedaGrpObjEquiv N T).injective <| by
    have h := congrArg (uliftYonedaGrpObjEquiv G T) hxy
    -- `(Grp.forget _).map j` is `j.hom.hom` by definition.
    have : Mono j.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map j))
    rwa [uliftYonedaGrpObjEquiv_map_hom_app, uliftYonedaGrpObjEquiv_map_hom_app,
      cancel_mono] at h
  range_eq_ker T := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker, G.toBigPushforward_hom_app_eq_one_iff, ← hj,
      (uliftYonedaGrpObjEquiv (J := Scheme.etaleTopology.over S) N T).surjective.exists]
    refine exists_congr fun y ↦ ?_
    rw [← (uliftYonedaGrpObjEquiv G T).injective.eq_iff, uliftYonedaGrpObjEquiv_map_hom_app]
  isLocallySurjective := G.isLocallySurjective_toBigPushforward i q

end

end CategoryTheory.Grp
