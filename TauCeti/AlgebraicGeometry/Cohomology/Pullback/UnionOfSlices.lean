/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.IdealSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Algebra.Field.Equiv

/-!
# The ideal of the two slices of a product has no first cohomology

Let `X` and `B` be proper and geometrically integral over a field `K`, with rational points `x₀`
and `b₀`, and let `I` be the ideal sheaf on `P = X ×_K B` of the union of the two slices
`X × {b₀}` and `{x₀} × B`. Then `H¹(P, I) = 0`
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_ker_inf_ker`).

By the exact sequence `Γ(P, 𝒪) → Γ(V(I), 𝒪) → H¹(P, I) → H¹(P, 𝒪)` there are two points. All
functions on the connected union `V(I)` are constants, so the first map is surjective. A class in
the image of `H¹(P, I)` restricts to zero on both slices, and a class in `H¹(P, 𝒪)` with this
property is zero
(`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyIntegral`).

The two slices meet exactly in the base point, over any base scheme
(`CategoryTheory.IsPullback.isIso_ker_sup_ker_subschemeι_comp`).

This vanishing lets a trivialization on the two faces of a family of products extend to the whole
family, which is the local step in the theorem of the cube.

## References

* D. Mumford, *Abelian Varieties*, §5, the Künneth formula for `H¹(X × Y, 𝒪)`, and §10, the
  theorem of the cube.
* [The Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

open AlgebraicGeometry

section BasePoint

variable {S X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S}

/-- The base point `(x₀, b₀)` of a product of schemes over `S` lies on the intersection
`V(ker sX ⊔ ker sB)` of the two slices `X × {b₀}` and `{x₀} × B`. -/
theorem ker_sup_ker_le_ker_comp (H : IsPullback pX π f b) {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) (hb₀ : b₀ ≫ b = 𝟙 _) :
    sX.ker ⊔ sB.ker ≤ (x₀ ≫ sX).ker :=
  sup_le (Scheme.Hom.le_ker_comp _ _)
    (H.comp_slice_eq_comp_slice hsX hsXb hsB hsBx hx₀ hb₀ ▸ Scheme.Hom.le_ker_comp _ _)

/-- **The two slices of a product meet exactly in the base point.** For `P = X ×_S B` with sections
`x₀` of `X` and `b₀` of `B`, the intersection `V(ker sX ⊔ ker sB)` of the slices `X × {b₀}` and
`{x₀} × B` maps isomorphically to `S`. -/
theorem isIso_ker_sup_ker_subschemeι_comp (H : IsPullback pX π f b) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    (hb₀ : b₀ ≫ b = 𝟙 _) [IsClosedImmersion sX] [IsClosedImmersion sB] :
    IsIso ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := by
  have hker := (sX.ker ⊔ sB.ker).ker_subschemeι
  -- The intersection is contained in each of the slices.
  have huX := IsClosedImmersion.lift_fac sX _ (le_sup_left.trans hker.ge)
  have huB := IsClosedImmersion.lift_fac sB _ (le_sup_right.trans hker.ge)
  have h₁ : (sX.ker ⊔ sB.ker).subschemeι ≫ pX =
      ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) ≫ x₀ := by
    have : (sX.ker ⊔ sB.ker).subschemeι ≫ pX =
        (IsClosedImmersion.lift sB _ (le_sup_right.trans hker.ge) ≫ b) ≫ x₀ := by
      rw [Category.assoc, ← hsBx, reassoc_of% huB]
    rw [reassoc_of% this, this, hx₀, Category.comp_id]
  have h₂ : (sX.ker ⊔ sB.ker).subschemeι ≫ π =
      ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) ≫ b₀ := by
    have : (sX.ker ⊔ sB.ker).subschemeι ≫ π =
        (IsClosedImmersion.lift sX _ (le_sup_left.trans hker.ge) ≫ f) ≫ b₀ := by
      rw [Category.assoc, ← hsXb, reassoc_of% huX]
    rw [H.w, reassoc_of% this, this, hb₀, Category.comp_id]
  have : Mono ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := ⟨fun g h hgh ↦ by
    rw [← cancel_mono (sX.ker ⊔ sB.ker).subschemeι]
    refine H.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, hgh, Category.assoc]
    · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, hgh, Category.assoc]⟩
  have : IsSplitEpi ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) :=
    ⟨⟨IsClosedImmersion.lift _ (x₀ ≫ sX)
      (hker.trans_le (H.ker_sup_ker_le_ker_comp hsX hsXb hsB hsBx hx₀ hb₀)), by
      rw [IsClosedImmersion.lift_fac_assoc, Category.assoc, reassoc_of% hsX, hx₀]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end BasePoint

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B}
  {f : X ⟶ Spec (.of K)} {b : B ⟶ Spec (.of K)}

/-- **The ideal of the union of the two slices of a product has no first cohomology.** Let `X` and
`B` be proper and geometrically integral over a field `K`, with rational points `x₀` and `b₀`, and
`P = X ×_K B`. If `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` are the slices, then
`H¹(P, I) = 0` for the ideal `I` of their union. -/
theorem subsingleton_cohomology_one_ker_inf_ker
    (H : IsPullback pX π f b) [IsSeparated f] [UniversallyClosed f] [GeometricallyIntegral f]
    [IsSeparated b] [UniversallyClosed b] [GeometricallyIntegral b]
    {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : Spec (.of K) ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) (hb₀ : b₀ ≫ b = 𝟙 _) :
    Subsingleton (Cohomology (sX.ker ⊓ sB.ker).sheaf 1) := by
  have : Flat pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : UniversallyClosed pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : GeometricallyIntegral pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated π := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion sX := sX.isClosedImmersion_of_comp_eq_id hsX
  have : IsClosedImmersion sB := sB.isClosedImmersion_of_comp_eq_id hsB
  have : IsIso f.appTop := f.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  have : IsIso b.appTop := b.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  have : IsIso pX.appTop :=
    TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop H.flip ⊤
  have : IsIso (pX ≫ f).appTop := by
    rw [Scheme.Hom.comp_appTop]
    infer_instance
  have hP : IsField Γ(P, ⊤) := (asIso (pX ≫ f).appTop).commRingCatIsoToRingEquiv.symm.isField
    ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.isField (Field.toIsField K))
  have : Nonempty (sX.ker ⊔ sB.ker).subscheme :=
    ⟨IsClosedImmersion.lift (sX.ker ⊔ sB.ker).subschemeι (x₀ ≫ sX)
      ((sX.ker ⊔ sB.ker).ker_subschemeι.trans_le
        (H.ker_sup_ker_le_ker_comp hsX hsXb hsB hsBx hx₀ hb₀)) (Classical.arbitrary _)⟩
  have hs := Scheme.IdealSheafData.surjective_appTop_subschemeι_inf sX.ker sB.ker hP
    (sX.surjective_appTop_subschemeι_ker (Scheme.Hom.surjective_appTop_of_comp_eq
      (f := pX ≫ f) (by rw [reassoc_of% hsX]) (ConcreteCategory.bijective_of_isIso f.appTop).2))
    (sB.surjective_appTop_subschemeι_ker (Scheme.Hom.surjective_appTop_of_comp_eq
      (f := π ≫ b) (by rw [reassoc_of% hsB]) (ConcreteCategory.bijective_of_isIso b.appTop).2))
  refine subsingleton_of_forall_eq 0 fun c ↦
    Scheme.IdealSheafData.eq_zero_of_cohomologyMap_sheafι_eq_zero _ hs ?_
  exact H.eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyIntegral hsX hsXb hsB
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sX inf_le_left 1 c)
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sB inf_le_right 1 c)

end CategoryTheory.IsPullback
