/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.ConstRepresentability
public import TauCeti.AlgebraicGeometry.PicardFunctor.GenusZero.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.LocallyConstant

/-!
# The Picard scheme of a genus-zero curve

For a smooth proper geometrically connected curve of genus zero, the Picard fppf sheaf is
represented by the disjoint union of copies of the base indexed by the integers. This also
applies to a conic without a rational point: each summand represents a class of the sheaf,
which need not be the class of a line bundle over the ground field.

The existence of the ground-field sections comes from `picardSheafPointsDegreeEquivOfGenusZero`;
their uniqueness on arbitrary tests comes from
`subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero`.
The local constancy of degree follows from
`isLocallyConstant_relativePicardFppfSheafDegree`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "f₀" => (X ↘ S₀)

variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- The full Picard fppf sheaf of a genus-zero curve is represented by the degree coproduct. -/
def relativePicardRepresentableByOfGenusEqZero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ((relativePicardFppfSheaf f₀).obj ⋙ CategoryTheory.forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S₀) ℤ) :=
  relativePicardRepresentableByDegreeCoproduct f₀
    (fun d ↦ (picardSheafPointsDegreeEquivOfGenusZero hg).symm d)
    (picardSheafPointsDegreeEquivOfGenusZero_symm_mem_relativePicardDegreeFppfSubfunctor hg)
    (fun d T ↦ X.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg d T)
    (fun _ σ ↦ isLocallyConstant_relativePicardFppfSheafDegree f₀ σ)

/-- An arbitrary test map classifies the section obtained by gluing the degree sections along
the summands of the coproduct. -/
theorem relativePicardRepresentableByOfGenusEqZero_homEquiv
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {T : Over S₀} (g : T ⟶ sigmaConstOver (S := S₀) ℤ) :
    (X.relativePicardRepresentableByOfGenusEqZero hg).homEquiv g =
      (picardSectionCoproductMap f₀
        (fun d ↦ (picardSheafPointsDegreeEquivOfGenusZero hg).symm d)).app (op T) ⟨g⟩ :=
  relativePicardRepresentableByDegreeCoproduct_homEquiv f₀ _ _ _ _ g

/-- A map through the degree-`d` summand classifies the pullback of the unique degree-`d`
section of the relative Picard fppf sheaf over `Spec k`. -/
@[simp↓]
theorem relativePicardRepresentableByOfGenusEqZero_homEquiv_comp_ι
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {T : Over S₀} (g : T ⟶ Over.mk (𝟙 S₀)) (d : ℤ) :
    (X.relativePicardRepresentableByOfGenusEqZero hg).homEquiv (g ≫ sigmaConstOverι d) =
      (relativePicardFppfSheaf f₀).obj.map g.op
        ((picardSheafPointsDegreeEquivOfGenusZero hg).symm d) :=
  relativePicardRepresentableByDegreeCoproduct_homEquiv_comp_ι f₀ _ _ _ _ g d

/-- The degree-`d` summand classifies the unique degree-`d` section over the ground field. -/
@[simp↓]
theorem relativePicardRepresentableByOfGenusEqZero_homEquiv_ι
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (d : ℤ) : (X.relativePicardRepresentableByOfGenusEqZero hg).homEquiv (sigmaConstOverι d) =
      (picardSheafPointsDegreeEquivOfGenusZero hg).symm d :=
  relativePicardRepresentableByDegreeCoproduct_homEquiv_ι f₀ _ _ _ _ d

/-- The degree-`d` component of the genus-zero Picard scheme is precisely the `d`th summand
of copies of the ground-field spectrum. -/
theorem
    relativePicardRepresentableByOfGenusEqZero_homEquiv_mem_relativePicardDegreeFppfSubfunctor_iff
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {T : Over S₀} (g : T ⟶ sigmaConstOver (S := S₀) ℤ) (d : ℤ) :
    (X.relativePicardRepresentableByOfGenusEqZero hg).homEquiv g ∈
        (relativePicardDegreeFppfSubfunctor f₀ d).obj (op T) ↔
      g = Over.mkIdTerminal.from T ≫ sigmaConstOverι d :=
  relativePicardRepresentableByDegreeCoproduct_homEquiv_mem_relativePicardDegreeFppfSubfunctor_iff
    f₀ _ _ _ _ g d

/-- A genus-zero curve has a Picard scheme, whether or not it has a rational point. -/
theorem hasPicardScheme_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    HasPicardScheme f₀ :=
  (X.relativePicardRepresentableByOfGenusEqZero hg).isRepresentable

end

end AlgebraicGeometry.Scheme
