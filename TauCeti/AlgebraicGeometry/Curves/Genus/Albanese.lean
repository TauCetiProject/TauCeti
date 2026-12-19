/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.AbelianVariety.RationalCurves
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Descent.Morphism
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The Abel–Jacobi morphism of a curve of genus zero

Every morphism from a smooth proper geometrically integral genus-zero curve over a field
to an abelian variety is constant. A finite separable extension splits the curve as a
projective line, and flat descent carries the resulting factorization back to the ground field.
The unique map from a pointed curve of genus zero to the trivial abelian variety has
the Albanese property. When the trivial abelian variety represents the degree-zero
Picard fppf sheaf, this gives the Albanese property of the Abel–Jacobi morphism.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

/-- Every morphism from a smooth proper geometrically integral curve of genus zero to an
abelian variety factors through a unique point of the abelian variety over the ground field. -/
theorem existsUnique_constant_of_genus_eq_zero
    (hg : X.genus k = 0)
    (A : AbelianVariety k) (f : Over.mk (X ↘ Spec (.of k)) ⟶ A.toOver) :
    ∃! c : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver, toUnit _ ≫ c = f := by
  obtain ⟨K, instField, instAlgebra, _, _, _, i, hi⟩ :=
    X.exists_finrank_le_two_and_iso_projectiveLine_of_genus_eq_zero
      (by simpa only [Scheme.genus_def] using hg)
  let e := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := X ↘ Spec (.of k)
  let F := Over.pullback e
  let iOver : F.obj (Over.mk p) ≅ projectiveLine.toOver K := Over.isoMk i hi
  let iA : (A.baseChange K).toOver ≅ F.obj A.toOver := eqToIso (A.baseChange_toOver K)
  obtain ⟨c, hc, _⟩ := projectiveLine.existsUnique_constant (A.baseChange K)
    (iOver.inv ≫ F.map f ≫ iA.inv)
  let c' := c ≫ iA.hom
  have hc' : F.map f = toUnit (F.obj (Over.mk p)) ≫ c' := by
    calc
      _ = iOver.hom ≫ (iOver.inv ≫ F.map f ≫ iA.inv) ≫ iA.hom := by simp [Category.assoc]
      _ = _ := by rw [hc]; simp [c', ← Category.assoc]
  have hP : pullback.fst p e ≫ f.left =
      pullback.snd p e ≫ (c'.left ≫ pullback.fst A.toOver.hom e) := by
    calc
      _ = (F.map f).left ≫ pullback.fst A.toOver.hom e := by simp [F, p]
      _ = _ := Over.comp_pullback_fst_of_toUnit_comp_eq e (F.map f) c' hc'.symm
  have : Surjective e := inferInstanceAs (Surjective
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (X ↘ Spec (.of k)))
  have : Flat p := inferInstanceAs (Flat (X ↘ Spec (.of k)))
  have : Surjective p := inferInstanceAs (Surjective (X ↘ Spec (.of k)))
  have : Flat e := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  obtain ⟨q, hq, hu⟩ :=
    p.existsUnique_comp_eq_of_pullback_fst_comp_eq_snd_comp e f.left
      (c'.left ≫ pullback.fst A.toOver.hom e) hP
  have hq_over : q ≫ A.toOver.hom = 𝟙 _ := (cancel_epi p).mp (by
    rw [← Category.assoc, hq, Category.comp_id]
    exact Over.w f)
  refine ⟨Over.homMk q hq_over, Over.OverMorphism.ext hq, fun d hd ↦ ?_⟩
  exact Over.OverMorphism.ext (hu d.left (congrArg Over.Hom.left hd))

/-- The unique map from a pointed smooth proper geometrically integral curve of genus zero
to the trivial abelian variety has the Albanese property. -/
theorem isAlbanese_one_of_genus_eq_zero
    (hg : X.genus k = 0) {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    AbelianVariety.IsAlbanese (basePoint hx₀ (𝟙_ (Over (Spec (.of k)))))
      (1 : Over.mk (X ↘ Spec (.of k)) ⟶ (AbelianVariety.trivial k).toOver) := by
  apply AbelianVariety.isAlbanese_one_of_forall_eq_one
  intro A f hf
  obtain ⟨c, hc, _⟩ := X.existsUnique_constant_of_genus_eq_zero hg A f
  exact AbelianVariety.eq_one_of_toUnit_comp_eq hf c hc

/-- For a pointed smooth proper geometrically integral curve of genus zero, the Abel–Jacobi
morphism has the Albanese property if the trivial abelian variety represents its degree-zero
Picard fppf sheaf. -/
theorem isAlbanese_abelJacobi_of_genus_eq_zero
    (hg : X.genus k = 0) {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hPic : ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
      CategoryTheory.forget AddCommGrpCat).RepresentableBy (AbelianVariety.trivial k).toOver) :
    AbelianVariety.IsAlbanese (basePoint hx₀ (𝟙_ (Over (Spec (.of k)))))
      (abelJacobi (X ↘ Spec (.of k)) hx₀ hPic) := by
  rw [(AbelianVariety.isTerminalTrivialToOver k).hom_ext
    (abelJacobi (X ↘ Spec (.of k)) hx₀ hPic) 1]
  exact X.isAlbanese_one_of_genus_eq_zero hg hx₀

end AlgebraicGeometry.Scheme
