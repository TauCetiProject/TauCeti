/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine.Injective
public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme

/-!
# The Picard scheme of the projective line

The relative Picard fppf sheaf of the projective line over a field is represented
by the integer-indexed disjoint union of copies of the base. Each copy classifies
the twist of the corresponding degree.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [Field k]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "π" => (projectiveLine k ↘ S₀)

/-- The natural bijections from maps to the degree-indexed coproduct to relative Picard
sections over the test scheme. -/
def relativePicardRepresentableBy :
    ((relativePicardFppfSheaf π).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S₀) ℤ) :=
  relativePicardRepresentableByCoproduct π
    (fun n ↦ picardSheafPoints.ofLineBundleClass π (Additive.ofMul (twistingSheafClass k n)))
    (fun T ↦ relativePicardCoproductMap_eq_picardSectionCoproductMap k ▸
      relativePicardCoproductMap_app_injective k T)
    (relativePicardCoproductMap_eq_picardSectionCoproductMap k ▸
      isLocallySurjective_relativePicardCoproductMap k)

/-- The representing equivalence evaluates the projective-line coproduct map on any test map. -/
theorem relativePicardRepresentableBy_homEquiv {T : Over S₀}
    (g : T ⟶ sigmaConstOver (S := S₀) ℤ) :
    (relativePicardRepresentableBy k).homEquiv g =
      (relativePicardCoproductMap k).app (op T) ⟨g⟩ := by
  rw [relativePicardCoproductMap_eq_picardSectionCoproductMap]
  exact relativePicardRepresentableByCoproduct_homEquiv π
    (fun n ↦ picardSheafPoints.ofLineBundleClass π (Additive.ofMul (twistingSheafClass k n))) _ _ g

/-- The relative Picard functor of the projective line over a field has a Picard scheme. -/
instance : HasPicardScheme π :=
  (relativePicardRepresentableBy k).isRepresentable

/-- The disjoint union of the copies of the base is isomorphic to the Picard scheme of the
projective line. -/
def degreeCoproductIsoPicardScheme : sigmaConstOver (S := S₀) ℤ ≅ picardScheme π :=
  picardSchemeIsoOfRepresentableBy π (relativePicardRepresentableBy k)

/-- The degree coproduct comparison is the isomorphism induced by its representation. -/
theorem degreeCoproductIsoPicardScheme_def :
    degreeCoproductIsoPicardScheme k =
      picardSchemeIsoOfRepresentableBy π (relativePicardRepresentableBy k) := by
  unfold degreeCoproductIsoPicardScheme
  rfl

/-- The degree `n` section of the representing scheme corresponds to the class of the
degree `n` twisting sheaf pulled back to the test scheme. -/
@[simp↓]
theorem relativePicardRepresentableBy_homEquiv_comp_ι {T : Over S₀}
    (g : T ⟶ Over.mk (𝟙 S₀)) (n : ℤ) :
    (relativePicardRepresentableBy k).homEquiv (g ≫ sigmaConstOverι n) =
      (relativePicardToFppfSheaf π).app (op T)
        (relativePicardAddPresheafMk π _
          (LineBundleClass.pullback (pullback.snd _ _) (twistingSheafClass k n))) := by
  rw [relativePicardRepresentableBy_homEquiv,
    relativePicardCoproductMap_eq_picardSectionCoproductMap]
  exact (picardSectionCoproductMap_app_comp_ι π
    (fun n ↦ picardSheafPoints.ofLineBundleClass π (Additive.ofMul (twistingSheafClass k n)))
    g n).trans
      (picardSheafPoints.map_ofLineBundleClass π g.op (Additive.ofMul (twistingSheafClass k n)))

/-- The bare inclusion of the degree `n` copy represents the class of the degree `n` twist. -/
@[simp↓]
theorem relativePicardRepresentableBy_homEquiv_ι (n : ℤ) :
    (relativePicardRepresentableBy k).homEquiv (sigmaConstOverι n) =
      (relativePicardToFppfSheaf π).app (op (Over.mk (𝟙 S₀)))
        (relativePicardAddPresheafMk π _
          (LineBundleClass.pullback (pullback.snd _ _) (twistingSheafClass k n))) := by
  simpa only [Category.id_comp] using
    relativePicardRepresentableBy_homEquiv_comp_ι k (𝟙 (Over.mk (𝟙 S₀))) n

end

end TauCeti.AlgebraicGeometry.projectiveLine
