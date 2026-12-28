/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Restriction of Picard classes over bases with trivial Picard group

Over test schemes with trivial Picard groups where sheafification is bijective,
line-bundle classes on the base changes identify with fppf Picard sections.
Naturality of this comparison identifies the corresponding restriction kernels.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The line-bundle comparison identifies the kernel of pullback along a test map with the
kernel of restriction in the relative fppf Picard sheaf. -/
def lineBundleClassPicardFppfRestrictionKerAddEquiv {T U : Over S} (i : U ⟶ T)
    [Subsingleton (LineBundleClass T.left)] [Subsingleton (LineBundleClass U.left)]
    (hT : Function.Bijective ((relativePicardToFppfSheaf f).app (op T)))
    (hU : Function.Bijective ((relativePicardToFppfSheaf f).app (op U))) :
    (LineBundleClass.pullbackHom ((Over.pullback f).map i).left).toAdditive.ker ≃+
      ((relativePicardFppfSheaf f).obj.map i.op).hom.ker := by
  exact (lineBundleClassPicardFppfAddEquivOfBijective f T hT).kerEquivOfComp
    (lineBundleClassPicardFppfAddEquivOfBijective f U hU)
    (map_lineBundleClassPicardFppfAddEquivOfBijective f i hT hU)

/-- On underlying classes the kernel comparison is the line-bundle comparison. -/
@[simp↓]
theorem lineBundleClassPicardFppfRestrictionKerAddEquiv_apply_val {T U : Over S} (i : U ⟶ T)
    [Subsingleton (LineBundleClass T.left)] [Subsingleton (LineBundleClass U.left)]
    (hT : Function.Bijective ((relativePicardToFppfSheaf f).app (op T)))
    (hU : Function.Bijective ((relativePicardToFppfSheaf f).app (op U)))
    (a : (LineBundleClass.pullbackHom ((Over.pullback f).map i).left).toAdditive.ker) :
    (lineBundleClassPicardFppfRestrictionKerAddEquiv f i hT hU a).val =
      lineBundleClassPicardFppfAddEquivOfBijective f T hT a.val := by
  unfold lineBundleClassPicardFppfRestrictionKerAddEquiv
  exact AddEquiv.coe_kerEquivOfComp_apply _ _ _ _

/-- The inverse kernel comparison recovers the line-bundle class representing the section. -/
@[simp↓]
theorem lineBundleClassPicardFppfRestrictionKerAddEquiv_symm_apply_val
    {T U : Over S} (i : U ⟶ T)
    [Subsingleton (LineBundleClass T.left)] [Subsingleton (LineBundleClass U.left)]
    (hT : Function.Bijective ((relativePicardToFppfSheaf f).app (op T)))
    (hU : Function.Bijective ((relativePicardToFppfSheaf f).app (op U)))
    (b : ((relativePicardFppfSheaf f).obj.map i.op).hom.ker) :
    ((lineBundleClassPicardFppfRestrictionKerAddEquiv f i hT hU).symm b).val =
      (lineBundleClassPicardFppfAddEquivOfBijective f T hT).symm b.val := by
  unfold lineBundleClassPicardFppfRestrictionKerAddEquiv
  exact AddEquiv.coe_kerEquivOfComp_symm_apply _ _ _ _

end TauCeti.AlgebraicGeometry
