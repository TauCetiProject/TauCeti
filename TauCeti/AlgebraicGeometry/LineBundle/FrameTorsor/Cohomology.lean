/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor
public import TauCeti.AlgebraicGeometry.Sites.Big.GmGrp
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Fppf.SheafLift
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Map
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift

/-!
# The Picard group as degree-one cohomology of the multiplicative group

An invertible sheaf determines its frame torsor. On any big site between the Zariski and fpqc
topologies, the negative of the cohomology class of the universe lift of that torsor identifies
the Picard group with `H¹(𝔾_m)`. The inverse action on frames uses `φ ↦ φ ∘ g⁻¹`, whereas the
usual Picard comparison uses multiplication of local generators by `g`. Negation compensates
for this convention. The tensor pairing of frames defines the contracted product in the lifted
universe, which contains the objects of the site. This applies to both the fppf and fpqc sites.
For a scheme `T` over any base, the Picard group of `T` is `H¹_fppf(T, 𝔾_m)`
(`AlgebraicGeometry.Scheme.lineBundleClassMulEquivFppfCohomology`), so this group vanishes exactly
when every invertible sheaf on `T` is trivial
(`AlgebraicGeometry.Scheme.subsingleton_fppfCohomology_Gm_one_iff`).

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8), the
  identification of the Picard group with degree-one cohomology of the multiplicative group.
* [Stacks Project, Lemma 21.6.1 (040E)](https://stacks.math.columbia.edu/tag/040E), the
  torsor of local generators with its ordinary multiplication action.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Scheme Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}

local instance : (J.over S).WEqualsLocallyBijective (Type (u + 1)) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{0, u, u + 1} (J.over S)

section BigSite

private def liftedFrameClassEquiv (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J) :
    LineBundleClass S ≃ Sheaf.NonabelianH1
      ((sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1, u}).obj (GmGrp S J hJ)) :=
  (LineBundleClass.frameTorsorClassEquiv hJ hZ).trans Sheaf.NonabelianH1.uliftEquiv.{u + 1}

private theorem liftedFrameClassEquiv_mk (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    (L : InvertibleSheaf S) :
    liftedFrameClassEquiv hJ hZ (LineBundleClass.mk L) =
      Sheaf.NonabelianH1.mk (frameTorsor L.obj hJ hZ).ulift.{u + 1} := by
  simp only [liftedFrameClassEquiv, Equiv.trans_apply, LineBundleClass.frameTorsorClassEquiv_apply,
    LineBundleClass.frameTorsorClass_mk, Sheaf.NonabelianH1.uliftEquiv_mk]

private def liftedFrameClassMulEquiv (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J) :
    LineBundleClass S ≃* Sheaf.NonabelianH1
      ((sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1, u}).obj (GmGrp S J hJ)) :=
  MulEquiv.mk' (liftedFrameClassEquiv hJ hZ) fun x y ↦ by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective x
    obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective y
    rw [← LineBundleClass.mk_tensorProduct, liftedFrameClassEquiv_mk, liftedFrameClassEquiv_mk,
      liftedFrameClassEquiv_mk, Sheaf.NonabelianH1.mk_mul_mk]
    let pair := Sheaf.Torsor.mulLiftUlift.{u + 1}
      (P := frameTorsor L.obj hJ hZ) (Q := frameTorsor M.obj hJ hZ)
      (R := frameTorsor (L.obj ⊗ M.obj) hJ hZ) (frameSheafTensor L.obj M.obj hJ)
      (fun T g l m ↦ frameSheafTensor_hom_app_smul_left T g l m)
      (fun T g l m ↦ frameSheafTensor_hom_app_smul_right T g l m)
    exact (Sheaf.NonabelianH1.mk_eq_mk_of_hom (pair ≫ Sheaf.Torsor.uliftMap
      (frameTorsorIsoOfIso hJ hZ (InvertibleSheaf.tensorProductObjIso L M).symm).hom)).symm

private theorem liftedFrameClassMulEquiv_mk (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    (L : InvertibleSheaf S) :
    liftedFrameClassMulEquiv hJ hZ (LineBundleClass.mk L) =
      Sheaf.NonabelianH1.mk (frameTorsor L.obj hJ hZ).ulift.{u + 1} :=
  liftedFrameClassEquiv_mk hJ hZ L

/-- The Picard group is degree-one cohomology of the multiplicative group on a big site whose
topology lies between the Zariski and fpqc topologies. -/
def lineBundleClassMulEquivBigH1 (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J) :
    LineBundleClass S ≃* Multiplicative (Sheaf.H.{u + 1} (GmULift S J hJ) 1) :=
  (liftedFrameClassMulEquiv hJ hZ).trans
    ((Sheaf.NonabelianH1.mapMulEquiv (GmULiftGrpIso S J hJ)).trans
      ((Sheaf.NonabelianH1.mulEquivSheafH.{u + 1, u + 1, u, u + 1} (GmULift S J hJ)).trans
        (MulEquiv.inv _)))

/-- In the big-site comparison, a line bundle gives the negative of the class of its lifted
frame torsor, compensating for the inverse action on frames. -/
@[simp]
lemma lineBundleClassMulEquivBigH1_mk (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    (L : InvertibleSheaf S) :
    lineBundleClassMulEquivBigH1 hJ hZ (LineBundleClass.mk L) =
      (Multiplicative.ofAdd (Sheaf.NonabelianH1.equivSheafH.{u + 1, u + 1, u, u + 1}
        (GmULift S J hJ) (Sheaf.NonabelianH1.map (GmULiftGrpIso S J hJ).hom
          (Sheaf.NonabelianH1.mk (frameTorsor L.obj hJ hZ).ulift.{u + 1}))))⁻¹ := by
  simp only [lineBundleClassMulEquivBigH1, MulEquiv.trans_apply,
    liftedFrameClassMulEquiv_mk, Sheaf.NonabelianH1.mapMulEquiv_apply,
    Sheaf.NonabelianH1.mulEquivSheafH_apply, MulEquiv.inv_apply]

end BigSite

/-- The Picard group of a scheme is degree-one cohomology of the multiplicative group on its
big fppf site. -/
def lineBundleClassMulEquivFppfH1 (S : Scheme.{u}) :
    LineBundleClass S ≃* Multiplicative (Sheaf.H.{u + 1} ((fppfSheafLift S).obj (Gm S)) 1) :=
  (lineBundleClassMulEquivBigH1 fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology).trans
    (AddEquiv.toMultiplicative
      ((Sheaf.functorH.{u + 1, u + 1, u, u + 1} (fppfTopology.over S) 1).mapIso
        (GmULiftFppfIso S)).addCommGroupIsoToAddEquiv)

/-- In the fppf comparison, a line bundle gives the negative of the class of its lifted frame
torsor, compensating for the inverse action on frames. -/
@[simp↓]
lemma lineBundleClassMulEquivFppfH1_mk {S : Scheme.{u}} (L : InvertibleSheaf S) :
    lineBundleClassMulEquivFppfH1 S (LineBundleClass.mk L) =
      (Multiplicative.ofAdd (Sheaf.H.map (GmULiftFppfIso S).hom 1
        (Sheaf.NonabelianH1.equivSheafH.{u + 1, u + 1, u, u + 1}
          (GmULift S fppfTopology fppfTopology_le_fpqcTopology)
          (Sheaf.NonabelianH1.map.{u + 1, u, u + 1}
            (GmULiftGrpIso S fppfTopology fppfTopology_le_fpqcTopology).hom
            (Sheaf.NonabelianH1.mk.{u + 1, u, u + 1}
              (frameTorsor L.obj fppfTopology_le_fpqcTopology
                zariskiTopology_le_fppfTopology).ulift.{u + 1})))))⁻¹ := by
  rw [lineBundleClassMulEquivFppfH1, MulEquiv.trans_apply, lineBundleClassMulEquivBigH1_mk, map_inv]
  -- The additive equivalence induced by `functorH` applies `H.map` to the forward sheaf map.
  rfl

/-- For an `S`-scheme `T`, the fppf cohomology of `T` with coefficients in the lift of `𝔾_m` of `S`
is the cohomology of the big fppf site of `T` with coefficients in the lift of `𝔾_m` of `T`. -/
def fppfCohomologyGmAddEquivH {S : Scheme.{u}} (T : Over S) (n : ℕ) :
    fppfCohomology ((fppfSheafLift S).obj (Gm S)) T n ≃+
      Sheaf.H.{u + 1} ((fppfSheafLift T.left).obj (Gm T.left)) n :=
  -- the terminal `T`-scheme, regarded as an `S`-scheme, is `T`
  let j : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T := Over.isoMk (Iso.refl _)
  (fppfCohomology.restrictAddEquiv _ j n).trans <|
    (fppfCohomology.baseEquiv _ T.hom (Over.mk (𝟙 T.left)) n).trans <|
      (fppfCohomology.mapAddEquiv (fppfSheafLiftGmOverMapPullbackIso T.hom) _ n).trans <|
        fppfCohomology.equivH _ n

/-- For a scheme `T` over any base, the Picard group of `T` is `H¹_fppf(T, 𝔾_m)`. For `T` the base
itself this is `lineBundleClassMulEquivFppfH1`. -/
def lineBundleClassMulEquivFppfCohomology {S : Scheme.{u}} (T : Over S) :
    LineBundleClass T.left ≃*
      Multiplicative (fppfCohomology ((fppfSheafLift S).obj (Gm S)) T 1) :=
  (lineBundleClassMulEquivFppfH1 T.left).trans
    (AddEquiv.toMultiplicative (fppfCohomologyGmAddEquivH T 1).symm)

/-- On the big fppf site of `T`, the class of a line bundle in `H¹_fppf(T, 𝔾_m)` is its class under
`lineBundleClassMulEquivFppfH1`. -/
@[simp↓]
lemma fppfCohomologyGmAddEquivH_lineBundleClassMulEquivFppfCohomology {S : Scheme.{u}}
    (T : Over S) (L : LineBundleClass T.left) :
    fppfCohomologyGmAddEquivH T 1 (lineBundleClassMulEquivFppfCohomology T L).toAdd =
      (lineBundleClassMulEquivFppfH1 T.left L).toAdd :=
  (fppfCohomologyGmAddEquivH T 1).apply_symm_apply _

/-- For an `S`-scheme `T`, the group `H¹_fppf(T, 𝔾_m)` vanishes exactly when every invertible sheaf
on `T` is trivial. -/
theorem subsingleton_fppfCohomology_Gm_one_iff {S : Scheme.{u}} (T : Over S) :
    Subsingleton (fppfCohomology ((fppfSheafLift S).obj (Gm S)) T 1) ↔
      Subsingleton (LineBundleClass T.left) :=
  ((lineBundleClassMulEquivFppfCohomology T).toEquiv.trans
    Multiplicative.toAdd).subsingleton_congr.symm

end AlgebraicGeometry.Scheme
