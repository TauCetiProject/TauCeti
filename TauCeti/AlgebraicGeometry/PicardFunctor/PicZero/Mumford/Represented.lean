/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# The represented Mumford morphism into `Pic⁰`

Given a representation of the translation-invariant rigidified Picard functor, the normalized
Mumford family of a line bundle with trivial cube class induces a morphism to the representing
scheme. This is a homomorphism for the represented group law. Pulling back the universal
rigidified line bundle along it recovers the normalized Mumford family with its rigidification.

## References

* The full Picard counterparts `mumfordMorphism` and
  `isMonHom_mumfordMorphism_of_cubeClass_eq_one` in
  `TauCeti.AlgebraicGeometry.PicardFunctor.Mumford.Represented`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {S : Scheme.{u}} {G P : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)

/-- The morphism classified by the normalized Mumford family in `Pic⁰`. -/
def mumfordPicardZeroMorphism : G ⟶ P :=
  (Functor.RepresentableBy.uliftYoneda G).homOfNatTrans hP (mumfordPicardZeroMap hc)

/-- The represented morphism sends each test point to its Mumford class. -/
@[simp↓]
theorem homEquiv'_comp_mumfordPicardZeroMorphism {T : Over S} (a : T ⟶ G) :
    hP.homEquiv' (a ≫ hP.mumfordPicardZeroMorphism hc) = mumfordPicardZeroHom hc T a := by
  rw [Functor.RepresentableBy.homEquiv', mumfordPicardZeroMorphism, homEquiv_comp_homOfNatTrans,
    uliftYoneda_homEquiv_apply, mumfordPicardZeroHom_apply]

/-- The represented Mumford morphism corresponds to its class at the identity test morphism. -/
@[simp↓]
theorem homEquiv'_mumfordPicardZeroMorphism :
    hP.homEquiv' (hP.mumfordPicardZeroMorphism hc) = mumfordPicardZeroHom hc G (𝟙 G) := by
  simpa only [Category.id_comp] using hP.homEquiv'_comp_mumfordPicardZeroMorphism hc (𝟙 G)

/-- The represented Mumford map of a pulled-back bundle is the composite of the original
homomorphism, the Mumford map of the bundle, and the represented dual homomorphism. -/
theorem mumfordPicardZeroMorphism_pullback {H Q : Over S} [MonObj H]
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] {M : InvertibleSheaf H.left}
    (hM : LineBundleClass.cubeClass (LineBundleClass.mk M) = 1) :
    hP.mumfordPicardZeroMorphism (L := (InvertibleSheaf.pullback f.left).obj M)
        (by rw [← LineBundleClass.pullback_mk]
            exact LineBundleClass.cubeClass_pullback_eq_one f hM) =
      f ≫ hQ.mumfordPicardZeroMorphism hM ≫ hP.rigidifiedPicardZeroPullbackMap hQ f := by
  apply hP.homEquiv'.injective
  rw [homEquiv'_mumfordPicardZeroMorphism, ← Category.assoc,
    homEquiv'_comp_rigidifiedPicardZeroPullbackMap, homEquiv'_comp_mumfordPicardZeroMorphism]
  apply rigidifiedPicardZeroFunctorι_app_injective G (op G)
  rw [rigidifiedPicardZeroFunctorPullback_ι_app, mumfordPicardZeroHom_apply,
    mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
  simpa only [Category.id_comp] using mumfordPicardMap_app_pullback f M (𝟙 G)

/-- The represented Mumford map of a tensor product is the pointwise product of the
represented Mumford maps of its two factors. -/
theorem mumfordPicardZeroMorphism_tensorProduct {M : InvertibleSheaf G.left}
    (hM : LineBundleClass.cubeClass (LineBundleClass.mk M) = 1) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    hP.mumfordPicardZeroMorphism (L := InvertibleSheaf.tensorProduct L M)
        (by rw [LineBundleClass.mk_tensorProduct, map_mul, hc, hM, _root_.mul_one]) =
      hP.mumfordPicardZeroMorphism hc * hP.mumfordPicardZeroMorphism hM := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  apply hP.homEquiv'.injective
  have h (a b : G ⟶ P) : hP.homEquiv' (a * b) = hP.homEquiv' a * hP.homEquiv' b :=
    hP.homEquiv'_mul (F := (rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat) a b
  rw [h, homEquiv'_mumfordPicardZeroMorphism, homEquiv'_mumfordPicardZeroMorphism,
    homEquiv'_mumfordPicardZeroMorphism]
  apply rigidifiedPicardZeroFunctorι_app_injective G (op G)
  rw [map_mul, mumfordPicardZeroHom_apply, mumfordPicardZeroHom_apply, mumfordPicardZeroHom_apply,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
  exact mumfordPicardMap_app_tensorProduct L M (𝟙 G)

-- Forgetting a commutative group through `GrpCat` gives the same underlying functor and
-- represented group law as forgetting directly to types.
private theorem homMulEquiv_comp_mumfordPicardZeroMorphism {T : Over S} (a : T ⟶ G) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    hP.homMulEquiv (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) T
      (a ≫ hP.mumfordPicardZeroMorphism hc) = mumfordPicardZeroHom hc T a := by
  rw [homMulEquiv_apply]
  exact hP.homEquiv'_comp_mumfordPicardZeroMorphism hc a

/-- The represented Mumford morphism is a homomorphism of monoid objects. -/
theorem isMonHom_mumfordPicardZeroMorphism :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    IsMonHom (hP.mumfordPicardZeroMorphism hc) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  apply (isMonHom_iff_mul_hom _).2
  let e := hP.homMulEquiv (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat)
    (G ⊗ G)
  apply e.injective
  rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
  simp only [e, map_mul, MonObj.mul_eq_mul, homMulEquiv_comp_mumfordPicardZeroMorphism]

/-- The represented Mumford morphism as a morphism of group schemes. -/
def mumfordPicardZeroGroupHom {G : Over S} [GrpObj G]
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    Grp.mk G ⟶ Grp.mk P := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  letI := hP.isMonHom_mumfordPicardZeroMorphism hc
  exact Grp.ofHom (hP.mumfordPicardZeroMorphism hc)

/-- The underlying map of the bundled group homomorphism is the represented Mumford morphism. -/
@[simp]
theorem mumfordPicardZeroGroupHom_hom_hom {G : Over S} [GrpObj G]
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    (hP.mumfordPicardZeroGroupHom hc).hom.hom = hP.mumfordPicardZeroMorphism hc := (rfl)

/-- The represented Mumford morphism kills precisely the points of the pairing kernel. -/
theorem comp_mumfordPicardZeroMorphism_eq_one_iff {G : Over S} [GrpObj G]
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)
    {T : Over S} (a : T ⟶ G) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    a ≫ hP.mumfordPicardZeroMorphism hc = 1 ↔
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let e := hP.homMulEquiv (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) T
  rw [← e.injective.eq_iff, map_one, homMulEquiv_comp_mumfordPicardZeroMorphism,
    ← ker_mumfordPicardZeroHom hc T, MonoidHom.mem_ker]

/-- Pulling back the universal family at the represented Mumford parameter gives the class
of the Mumford family at that test point. -/
theorem mk_pullback_rigidifiedPicardZeroUniversalBundle_mumfordPicardZeroMorphism
    {T : Over S} (a : T ⟶ G) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (a ≫ hP.mumfordPicardZeroMorphism hc)) hP.rigidifiedPicardZeroUniversalBundle) =
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) a)
      (mumfordRigidifiedLineBundle L)) := by
  rw [mk_pullback_rigidifiedPicardZeroUniversalBundle, homEquiv'_comp_mumfordPicardZeroMorphism,
    mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
    mumfordPicardMap_app, RigidifiedLineBundleClass.pullback_mk]

/-- The pullback of the universal bundle along the represented Mumford morphism is the
normalized Mumford bundle, with the trivializations along the unit of the second factor
preserved. -/
theorem
    nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle_mumfordPicardZeroMorphism :
    Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (hP.mumfordPicardZeroMorphism hc)) hP.rigidifiedPicardZeroUniversalBundle)
      (mumfordRigidifiedLineBundle L)) := by
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  calc
    _ = RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
          (𝟙 G)) (mumfordRigidifiedLineBundle L)) := by
      simpa only [Category.id_comp] using
        hP.mk_pullback_rigidifiedPicardZeroUniversalBundle_mumfordPicardZeroMorphism hc (𝟙 G)
    _ = _ := by
      rw [← RigidifiedLineBundleClass.pullback_mk]
      exact RigidifiedLineBundleClass.pullback_id (by simp) (by simp) _ _

/-- The normalized Mumford bundle characterizes the represented Mumford morphism among
all morphisms to the Picard-zero representative. -/
theorem eq_mumfordPicardZeroMorphism_iff (d : G ⟶ P) :
    d = hP.mumfordPicardZeroMorphism hc ↔
      Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) d)
        hP.rigidifiedPicardZeroUniversalBundle) (mumfordRigidifiedLineBundle L)) := by
  exact hP.eq_iff_nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle
    (nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle_mumfordPicardZeroMorphism
      hP hc) d

end

end CategoryTheory.Functor.RepresentableBy
