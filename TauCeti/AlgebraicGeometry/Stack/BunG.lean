/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.AffineScheme.BaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Basic
import TauCeti.CategoryTheory.Comma.Over.Post
import TauCeti.CategoryTheory.Sites.Descent.Precomposition

/-!
# The fppf stack of bundles

For a family `p : X ⟶ B` and an affine group scheme `G` over `X`, the groupoid of
`G`-bundles over a test scheme `S` over `B` is the groupoid of fppf torsors under the
pullback of `G` to `S ×[B] X`. This defines a stack on the big fppf site of `B`
(`TauCeti.GroupScheme.bundlePseudofunctor`). Extending to all schemes gives
`TauCeti.GroupScheme.bunG` with its projection to `B`.

For a smooth projective curve over a field this is the stack of bundles considered by
Heinloth, *Uniformization of G-bundles*, Proposition 1, and Arasteh Rad and Hartl,
*Uniformizing the moduli stacks of global G-shtukas*, Theorem 2.5. The stack condition
alone requires no smoothness or properness. It follows by direct image of the stack of
torsors along `p` by `Pseudofunctor.isStack_comp`. Base change preserves covers and
pullbacks, so `Over.representablyFlat_post` gives flatness on slices.

We use `TauCeti.GroupScheme.torsorPseudofunctor` on the big site of `X` and share
the extension `StackInGroupoids.sigmaOver` with `TauCeti.GroupScheme.classifyingStack`.
The equivalence `bunG.autTrivialEquiv` identifies automorphisms of the trivial bundle with
sections of `G`, compatibly with pullback. It transports `Sheaf.Torsor.trivialOverEndEquiv`
along the comparison between sheaf torsors and geometric torsors. For a constant
group on a smooth projective geometrically connected curve over a field `k`, this
gives the group of `k`-points, finite when `k` is finite and the group has finite type.
-/

public section

universe u

open CategoryTheory Opposite AlgebraicGeometry Bicategory

namespace TauCeti.GroupScheme

variable {X B : Scheme.{u}} (p : X ⟶ B) (G : Grp (Over X)) [IsAffineHom G.X.hom]

/-- The groupoids of bundles on the base changes of `X`, with their coherent pullback functors. -/
-- Expose the fibres as categories of geometric torsors.
@[expose]
noncomputable def bundlePseudofunctor : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (Over.pullback p).op.toPseudofunctor.comp (torsorPseudofunctor G)

/-- The fibre over `S` consists of fppf torsors under the group scheme on `S ×[B] X`
obtained by pulling back `G` along the second projection. Arrows are equivariant maps. -/
@[simp]
lemma bundlePseudofunctor_obj (S : Over B) :
    (bundlePseudofunctor p G).obj (.mk (op S)) =
      Cat.of ((Scheme.fppfTopology.over (Limits.pullback S.hom p)).torsorProperty
        ((Over.pullback (Limits.pullback.snd S.hom p)).mapGrp.obj G)).FullSubcategory :=
  rfl

/-- Pullback of bundles along `f` is the torsor pullback along `f ×[B] X`. -/
@[simp]
lemma bundlePseudofunctor_map_toFunctor {S S' : Over B} (f : S' ⟶ S) :
    ((bundlePseudofunctor p G).map f.op.toLoc).toFunctor =
      ((torsorPseudofunctor G).map ((Over.pullback p).map f).op.toLoc).toFunctor :=
  rfl

/-- Every equivariant map between bundles in the same fibre is invertible. -/
instance (S : LocallyDiscrete (Over B)ᵒᵖ) : IsGroupoid ((bundlePseudofunctor p G).obj S) :=
  inferInstanceAs (IsGroupoid ((torsorPseudofunctor G).obj
    (.mk (op ((Over.pullback p).obj S.as.unop)))))

/-- Objects and arrows of the groupoids of bundles satisfy effective fppf descent. -/
instance isStack_bundlePseudofunctor :
    (bundlePseudofunctor p G).IsStack (Scheme.fppfTopology.over B) :=
  Pseudofunctor.isStack_comp (torsorPseudofunctor G)
    (Scheme.fppfTopology.coverPreserving_overPullback p)

/-- The stack of bundles on `X` under `G`. Over a scheme `S` an object is a map `S ⟶ B`
and a bundle on the corresponding base change of `X`. -/
-- The projection uses the description as a dependent sum.
@[expose]
noncomputable def bunG : AlgebraicGeometry.StackInGroupoids.{u} :=
  AlgebraicGeometry.StackInGroupoids.sigmaOver (bundlePseudofunctor p G)

/-- Over all schemes the bundle stack is the dependent sum over maps to the base. -/
@[simp]
lemma bunG_toSchPseudofunctor :
    (bunG p G).toSchPseudofunctor = Pseudofunctor.sigmaOver (bundlePseudofunctor p G) :=
  (rfl)

namespace bunG

open TauCeti.AlgebraicGeometry.StackInGroupoids

/-- The projection of the bundle stack to the base of the family. -/
noncomputable def toBase : (bunG p G).Hom (ofScheme B) :=
  -- bunG is the sigmaOver stack by definition, with the same projection to ofScheme B.
  sigmaOver.toBase (bundlePseudofunctor p G)

/-- The bundle stack projects to the base by the first projection of the dependent sum. -/
lemma toBase_def : toBase p G = Pseudofunctor.sigmaOver.fst.{u + 1} (bundlePseudofunctor p G) :=
  sigmaOver.toBase_def _

/-- The projection recovers the structure map of the test scheme. -/
@[simp]
lemma objEquiv_toBase_app_toFunctor_obj {S : Scheme.{u}}
    (x : (bunG p G).toSchPseudofunctor.obj (.mk (op S))) :
    ofScheme.objEquiv B S (((toBase p G).app (.mk (op S))).toFunctor.obj x) =
      Pseudofunctor.sigmaOver.Obj.base x := by
  rw [toBase_def, ← sigmaOver.toBase_def]
  -- The source and target agree by bunG_toSchPseudofunctor and ofScheme_toSchPseudofunctor.
  exact sigmaOver.objEquiv_toBase_app_toFunctor_obj (bundlePseudofunctor p G) x

open scoped MonObj

variable (S : Over B)

/-- The trivial bundle on `S ×[B] X`, obtained from the regular left torsor of the
sheaf of points by the equivalence with geometric torsors. -/
-- The formulas for the arrows below use the transported regular torsor as source and target.
@[expose]
noncomputable def trivial : (bundlePseudofunctor p G).obj (.mk (op S)) :=
  (torsorOverEquivalence.{u + 1} G ((Over.pullback p).obj S)).functor.obj
    (Sheaf.Torsor.trivial (((Scheme.fppfTopology.over X).uliftYonedaGrp.{u + 1}.obj G).over
      ((Over.pullback p).obj S)))

/-- Automorphisms of the trivial bundle are sections of `G` over `S ×[B] X`.
A section acts on the regular left torsor by right multiplication by its inverse. -/
noncomputable def autTrivialEquiv :
    Aut (trivial p G S) ≃* ((Over.pullback p).obj S ⟶ G.X) :=
  let T := (Over.pullback p).obj S
  let H := (Scheme.fppfTopology.over X).uliftYonedaGrp.{u + 1}.obj G
  let e := (torsorOverEquivalence.{u + 1} G T).fullyFaithfulFunctor.mulEquivEnd
    (Sheaf.Torsor.trivial (H.over T))
  (Aut.unitsEndEquivAut _).symm.trans ((Units.mapEquiv (e.symm.trans
    ((Sheaf.Torsor.trivialOverEndEquiv H T).trans
      (GrothendieckTopology.uliftYonedaGrpObjEquiv G (op T))))).trans toUnits.symm)

/-- The automorphism attached to a section is the transport of the corresponding
translation on the trivial sheaf torsor. -/
lemma autTrivialEquiv_symm_apply_asIso_hom (g : (Over.pullback p).obj S ⟶ G.X) :
    ((autTrivialEquiv p G S).symm g).asIso.hom =
      (torsorOverEquivalence.{u + 1} G ((Over.pullback p).obj S)).functor.map
        (((Sheaf.Torsor.trivialOverEndEquiv
          ((Scheme.fppfTopology.over X).uliftYonedaGrp.{u + 1}.obj G)
          ((Over.pullback p).obj S)).symm
            ((GrothendieckTopology.uliftYonedaGrpObjEquiv G _).symm g)).asHom) :=
  (rfl)

section Pullback

variable {S} {S' : Over B} (f : S' ⟶ S)

/-- Pulling back the trivial bundle gives the trivial bundle. The regular sheaf torsor
restricts to the regular torsor, so only the unit of the geometric comparison enters. -/
noncomputable def pullbackTrivialIso :
    ((bundlePseudofunctor p G).map f.op.toLoc).toFunctor.obj (trivial p G S) ≅ trivial p G S' :=
  let H := (Scheme.fppfTopology.over X).uliftYonedaGrp.{u + 1}.obj G
  let T := (Over.pullback p).obj S
  let e := torsorOverEquivalence.{u + 1} G T
  let F := Sheaf.Torsor.overMapPullback ((Over.pullback p).map f) (G := H) ⋙
    (torsorOverEquivalence.{u + 1} G ((Over.pullback p).obj S')).functor
  F.mapIso (e.unitIso.symm.app (Sheaf.Torsor.trivial (H.over T)))

/-- The comparison map is the restriction of the inverse unit at the regular torsor,
transported back to geometric torsors. -/
lemma pullbackTrivialIso_hom :
    (pullbackTrivialIso p G f).hom =
      (torsorOverEquivalence.{u + 1} G ((Over.pullback p).obj S')).functor.map
        ((Sheaf.Torsor.overMapPullback ((Over.pullback p).map f)).map
          ((torsorOverEquivalence.{u + 1} G ((Over.pullback p).obj S)).unitInv.app
            (Sheaf.Torsor.trivial
              (((Scheme.fppfTopology.over X).uliftYonedaGrp.{u + 1}.obj G).over
                ((Over.pullback p).obj S))))) :=
  (rfl)

/-- Pullback of automorphisms of the trivial bundle corresponds to restriction of
sections along the map of base changes of `X`. -/
@[reassoc]
lemma map_autTrivialEquiv_symm_comp_pullbackTrivialIso_hom (g : (Over.pullback p).obj S ⟶ G.X) :
    ((bundlePseudofunctor p G).map f.op.toLoc).toFunctor.map
        ((autTrivialEquiv p G S).symm g).asIso.hom ≫ (pullbackTrivialIso p G f).hom =
      (pullbackTrivialIso p G f).hom ≫
        ((autTrivialEquiv p G S').symm ((Over.pullback p).map f ≫ g)).asIso.hom := by
  let H := (Scheme.fppfTopology.over X).uliftYonedaGrp.{u + 1}.obj G
  let T := (Over.pullback p).obj S
  let T' := (Over.pullback p).obj S'
  let a := (Over.pullback p).map f
  let e := torsorOverEquivalence.{u + 1} G T
  let e' := torsorOverEquivalence.{u + 1} G T'
  let F := Sheaf.Torsor.overMapPullback a (G := H)
  let x : H.obj.obj (op T) := (GrothendieckTopology.uliftYonedaGrpObjEquiv G _).symm g
  let φ := ((Sheaf.Torsor.trivialOverEndEquiv H T).symm x).asHom
  have hx : H.obj.map a.op x =
      (GrothendieckTopology.uliftYonedaGrpObjEquiv G (op T')).symm (a ≫ g) := by
    apply (GrothendieckTopology.uliftYonedaGrpObjEquiv G _).injective
    rw [GrothendieckTopology.uliftYonedaGrpObjEquiv_map, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, Quiver.Hom.unop_op]
  have hφ := Sheaf.Torsor.overMapPullback_map_trivialOverEndEquiv_symm_apply_asHom a x
  rw [hx] at hφ
  -- Transport this equality across the naturality square of the inverse unit.
  have h := congrArg (F ⋙ e'.functor).map (e.unitInv.naturality φ)
  simp only [Functor.map_comp, Functor.comp_map, Functor.id_map] at h
  rw [autTrivialEquiv_symm_apply_asIso_hom, autTrivialEquiv_symm_apply_asIso_hom,
    pullbackTrivialIso_hom]
  -- The source of the comparison depends on the pullback functor. By
  -- bundlePseudofunctor_map_toFunctor and torsorPseudofunctor_map_toFunctor this is
  -- e.inverse ⋙ F ⋙ e'.functor by definition, and trivial is the image under e.functor.
  exact h.trans (congrArg (e'.functor.map (F.map (e.unitInv.app _)) ≫ ·)
    (congrArg e'.functor.map hφ))

end Pullback

section Constant

open scoped CategoryTheory.Obj

variable (H : Grp (Over B)) [IsAffineHom H.X.hom]

/-- Suppose `H` is affine over `B` and `S` is affine. If projection from `S ×[B] X` to
`S` induces an isomorphism on global functions, automorphisms of the trivial bundle
under the pullback of `H` are the `S`-points of `H`. -/
noncomputable def autTrivialEquivOfIsIsoAppTop [IsAffine S.left]
    (h : IsIso (Limits.pullback.fst S.hom p).appTop) :
    Aut (trivial p ((Over.pullback p).mapGrp.obj H) S) ≃* (S ⟶ H.X) :=
  (autTrivialEquiv p ((Over.pullback p).mapGrp.obj H) S).trans
    (MulEquiv.ofBijective (Over.pullback p).homMonoidHom
      (TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isAffineHom_of_isIso_appTop p
        (Y := S) (Y' := H.X) h)).symm

/-- An `S`-point acts through its pullback to `S ×[B] X`. -/
@[simp]
lemma autTrivialEquivOfIsIsoAppTop_symm_apply [IsAffine S.left]
    (h : IsIso (Limits.pullback.fst S.hom p).appTop) (g : S ⟶ H.X) :
    (autTrivialEquivOfIsIsoAppTop p S H h).symm g =
      (autTrivialEquiv p ((Over.pullback p).mapGrp.obj H) S).symm ((Over.pullback p).map g) :=
  (rfl)

variable {k : Type u} [Field k]
  [UniversallyClosed p] [GeometricallyReduced p] [GeometricallyConnected p]
  (s : Spec (.of k) ⟶ B)

/-- Let `p` be universally closed, geometrically reduced and geometrically connected,
and let `H` be affine over `B`. The fibre of `p` at `s` then has global functions `k`,
so automorphisms of the trivial bundle under the pullback of `H` over `s` identify
with points of `H` above `s`. -/
noncomputable def autTrivialEquivOfBaseChange :
    Aut (trivial p ((Over.pullback p).mapGrp.obj H) (Over.mk s)) ≃* (Over.mk s ⟶ H.X) := by
  have h : IsIso (Limits.pullback.fst s p).appTop := by
    let ov : (Limits.pullback s p).Over (Spec (.of k)) := ⟨Limits.pullback.fst s p⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (@Scheme.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected
        _ k _ ov (inferInstanceAs (UniversallyClosed (Limits.pullback.fst s p)))
        (inferInstanceAs (GeometricallyReduced (Limits.pullback.fst s p)))
        (inferInstanceAs (GeometricallyConnected (Limits.pullback.fst s p))))
  have : IsAffine (Over.mk s).left := inferInstanceAs (IsAffine (Spec (.of k)))
  exact autTrivialEquivOfIsIsoAppTop p (Over.mk s) H h

/-- The section of the pulled back group giving a constant automorphism is the pullback
of the point of the original group. -/
@[simp]
lemma autTrivialEquivOfBaseChange_symm_apply (g : Over.mk s ⟶ H.X) :
    (autTrivialEquivOfBaseChange p H s).symm g =
      (autTrivialEquiv p ((Over.pullback p).mapGrp.obj H) (Over.mk s)).symm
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
    Finite (Aut (trivial p ((Over.pullback p).mapGrp.obj H) (Over.mk s))) := by
  let e := autTrivialEquivOfBaseChange p H s
  have := (Limits.pullback.snd H.X.hom s).finite_points (L := k)
  have hid : Spec.algebraMap k k = 𝟙 _ := by
    -- The algebra map from k to itself is the identity by definition.
    exact Spec.map_id (CommRingCat.of k)
  -- The structure map of Over.mk s in Over.w is s by definition.
  refine Finite.of_injective (fun a ↦
    (⟨Limits.pullback.lift (e a).left (𝟙 _) ((Over.w (e a)).trans (Category.id_comp s).symm),
      by rw [Limits.pullback.lift_snd, hid]⟩ :
      {x : Spec (.of k) ⟶ Limits.pullback H.X.hom s //
        x ≫ Limits.pullback.snd _ _ = Spec.algebraMap k k})) ?_
  intro a b h
  apply e.injective
  apply Over.OverMorphism.ext
  simpa only [Limits.pullback.lift_fst] using
    congrArg (fun x ↦ x.val ≫ Limits.pullback.fst H.X.hom s) h

end bunG

end TauCeti.GroupScheme
