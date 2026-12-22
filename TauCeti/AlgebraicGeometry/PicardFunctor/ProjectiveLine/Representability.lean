/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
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
local notation "J" => Scheme.fppfTopology.over S₀

/-- The degree-indexed coproduct represents the relative Picard sheaf of the projective line.
On the summand indexed by `n`, this isomorphism classifies the twist of degree `n`. -/
def relativePicardCoproductIso :
    uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S₀) ℤ) ≅
      (relativePicardFppfSheaf π).obj ⋙ forget AddCommGrpCat := by
  let φ : (GrothendieckTopology.uliftYoneda.{u + 1} J).obj
      (sigmaConstOver (S := S₀) ℤ) ⟶
      (sheafCompose J (forget AddCommGrpCat.{u + 1})).obj (relativePicardFppfSheaf π) :=
    ⟨relativePicardCoproductMap k⟩
  have hinj : Sheaf.IsLocallyInjective φ :=
    Presheaf.isLocallyInjective_of_injective J φ.hom
      (fun T ↦ relativePicardCoproductMap_app_injective k T.unop)
  have hsurj : Sheaf.IsLocallySurjective φ := isLocallySurjective_relativePicardCoproductMap k
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨hinj, hsurj⟩
  exact (sheafToPresheaf J (Type (u + 1))).mapIso (asIso φ)

/-- The forward map of the representing isomorphism is the degree-coproduct comparison. -/
@[simp]
theorem relativePicardCoproductIso_hom_app (T : Over S₀) :
    (relativePicardCoproductIso k).hom.app (op T) =
      (relativePicardCoproductMap k).app (op T) := by
  unfold relativePicardCoproductIso
  rfl

/-- The natural bijections from maps to the degree-indexed coproduct to relative Picard
sections over the test scheme. -/
def relativePicardRepresentableBy :
    ((relativePicardFppfSheaf π).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S₀) ℤ) :=
  (Functor.RepresentableBy.equivUliftYonedaIso _ _).symm (relativePicardCoproductIso k)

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
  calc
    (relativePicardRepresentableBy k).homEquiv (g ≫ sigmaConstOverι n) =
        (relativePicardCoproductIso k).hom.app (op T) ⟨g ≫ sigmaConstOverι n⟩ := by
      simp only [relativePicardRepresentableBy,
        Functor.RepresentableBy.equivUliftYonedaIso_symm_apply_homEquiv,
        Equiv.trans_apply, equivEquivIso_inv, Iso.toEquiv_apply,
        Equiv.ulift_symm_apply, Iso.app_hom]
    _ = (relativePicardCoproductMap k).app (op T) ⟨g ≫ sigmaConstOverι n⟩ := by
      rw [relativePicardCoproductIso_hom_app]
    _ = _ := by
      rw [relativePicardCoproductMap_eq_picardClassCoproductMap]
      exact picardClassCoproductMap_app_comp_ι π (twistingSheafClass k) g n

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
