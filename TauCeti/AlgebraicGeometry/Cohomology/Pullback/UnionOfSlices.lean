/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.IdealSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import Mathlib.Algebra.Field.Equiv

/-!
# The ideal of the two slices of a product has no first cohomology on fibres

Let `X` and `B` be proper over a scheme `S`, with geometrically reduced and geometrically connected
fibres and with sections `x₀` and `b₀`, and let `I` be the ideal sheaf on `P = X ×_S B` of the union
of the two slices `X × {b₀}` and `{x₀} × B`. For every morphism `Spec K ⟶ S` from the spectrum of a
field, the inverse image `I_K` of `I` in `P_K = P ×_S Spec K` satisfies `H¹(P_K, I_K) = 0`
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_comap_ker_inf_ker`). For `S = Spec K` this
is the vanishing of `H¹(P, I)`
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_ker_inf_ker`).

The two slices meet in a copy of `S`, which is flat over `S`, so the formation of `I` commutes with
base change (`AlgebraicGeometry.Scheme.IdealSheafData.comap_inf_of_isPullback`), and we may assume
that `S = Spec K`. By the exact sequence `Γ(P, 𝒪) → Γ(V(I), 𝒪) → H¹(P, I) → H¹(P, 𝒪)` there are
then two points. All functions on the connected union `V(I)` are constants, so the first map is
surjective. A class in the image of `H¹(P, I)` restricts to zero on both slices, and a class in
`H¹(P, 𝒪)` with this property is zero
(`eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyReduced_of_geometricallyConnected`,
in the namespace `CategoryTheory.IsPullback`).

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

variable {K : Type u} [Field K]

/-- **The ideal of the union of the two slices of a product has no first cohomology.** Let `X` and
`B` be proper, geometrically reduced and geometrically connected over a field `K`, with rational
points `x₀` and `b₀`, and `P = X ×_K B`. Then `H¹(P, I) = 0` for the ideal `I` of the union of the
slices `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)`. -/
theorem subsingleton_cohomology_one_ker_inf_ker {X B P : Scheme.{u}} {pX : P ⟶ X}
    {π : P ⟶ B} {f : X ⟶ Spec (.of K)} {b : B ⟶ Spec (.of K)} (H : IsPullback pX π f b)
    [IsSeparated f] [UniversallyClosed f] [GeometricallyReduced f] [GeometricallyConnected f]
    [IsSeparated b] [UniversallyClosed b] [GeometricallyReduced b] [GeometricallyConnected b]
    {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : Spec (.of K) ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) :
    Subsingleton (Cohomology (sX.ker ⊓ sB.ker).sheaf 1) := by
  -- `B ⟶ Spec K` is flat and surjective, hence an epimorphism, so `x₀` is a rational point.
  have : Epi b := Flat.epi_of_flat_of_surjective b
  have hx₀ := H.flip.section_comp_eq_id_of_slice hsB hsBx
  have : Flat pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : UniversallyClosed pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated π := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion sX := sX.isClosedImmersion_of_comp_eq_id hsX
  have : IsClosedImmersion sB := sB.isClosedImmersion_of_comp_eq_id hsB
  have : IsIso f.appTop := f.isIso_appTop_of_geometricallyReduced_of_geometricallyConnected
  have : IsIso b.appTop := b.isIso_appTop_of_geometricallyReduced_of_geometricallyConnected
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
        (H.ker_sup_ker_le_ker_comp hsX hsXb hsB hsBx hx₀)) (Classical.arbitrary _)⟩
  have hs := Scheme.IdealSheafData.inf_subschemeι_appTop_surjective sX.ker sB.ker hP
    (sX.ker_subschemeι_appTop_surjective (Scheme.Hom.appTop_surjective_of_comp_eq
      (f := pX ≫ f) (by rw [reassoc_of% hsX]) (ConcreteCategory.bijective_of_isIso f.appTop).2))
    (sB.ker_subschemeι_appTop_surjective (Scheme.Hom.appTop_surjective_of_comp_eq
      (f := π ≫ b) (by rw [reassoc_of% hsB]) (ConcreteCategory.bijective_of_isIso b.appTop).2))
  refine subsingleton_of_forall_eq 0 fun c ↦
    Scheme.IdealSheafData.eq_zero_of_cohomologyMap_sheafι_eq_zero _ hs ?_
  exact H.eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyReduced_of_geometricallyConnected
    hsX hsXb hsB
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sX inf_le_left 1 c)
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sB inf_le_right 1 c)

/-- **The ideal of the union of the two slices of a product has no first cohomology on the fibres.**
Let `X` and `B` be proper over a scheme `S`, with geometrically reduced and geometrically connected
fibres and with sections `x₀` and `b₀`, and `P = X ×_S B`. Let `I` be the ideal of the union of the
slices `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)`. If `Z` is the base change of `P` along a morphism
`Spec K ⟶ S` from the spectrum of a field, then `H¹(Z, I_Z) = 0` for the inverse image `I_Z` of
`I`. -/
theorem subsingleton_cohomology_one_comap_ker_inf_ker {S X B P : Scheme.{u}} {pX : P ⟶ X}
    {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S} (H : IsPullback pX π f b)
    [IsSeparated f] [UniversallyClosed f] [GeometricallyReduced f] [GeometricallyConnected f]
    [IsSeparated b] [UniversallyClosed b] [GeometricallyReduced b] [GeometricallyConnected b]
    {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    {t : Spec (.of K) ⟶ S} {Z : Scheme.{u}} {g : Z ⟶ P}
    {z : Z ⟶ Spec (.of K)} (HZ : IsPullback g z (pX ≫ f) t) :
    Subsingleton (Cohomology ((sX.ker ⊓ sB.ker).comap g).sheaf 1) := by
  have : IsSeparated pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated π := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion sX := sX.isClosedImmersion_of_comp_eq_id hsX
  have : IsClosedImmersion sB := sB.isClosedImmersion_of_comp_eq_id hsB
  have := epi_of_epi_fac hx₀
  have hb₀ := H.section_comp_eq_id_of_slice hsX hsXb
  have hsBf : sB ≫ pX ≫ f = b := by rw [H.w, reassoc_of% hsB]
  let sX' : pullback f t ⟶ Z := HZ.lift (pullback.fst f t ≫ sX) (pullback.snd f t)
    (by simp only [Category.assoc, reassoc_of% hsX, pullback.condition])
  let sB' : pullback b t ⟶ Z := HZ.lift (pullback.fst b t ≫ sB) (pullback.snd b t)
    (by simp only [Category.assoc, hsBf, pullback.condition])
  have HX : IsPullback sX' (pullback.fst f t) g sX :=
    ((IsPullback.of_hasPullback f t).of_bot_of_comp_eq HZ (by rw [reassoc_of% hsX])
      (HZ.lift_fst _ _ _) (HZ.lift_snd _ _ _)).flip
  have HB : IsPullback sB' (pullback.fst b t) g sB :=
    ((IsPullback.of_hasPullback b t).of_bot_of_comp_eq HZ hsBf
      (HZ.lift_fst _ _ _) (HZ.lift_snd _ _ _)).flip
  -- The slices meet in a copy of `S`, so the ideal of their union commutes with the base change to
  -- `K`, and `I_Z` is the ideal of the union of the slices of `Z = X_K ×_K B_K`.
  have := H.isIso_ker_sup_ker_subschemeι_comp hsX hsXb hsB hsBx hx₀
  rw [Scheme.IdealSheafData.comap_inf_of_isPullback _ _ HZ,
    ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback sX HX,
    ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback sB HB]
  have HP : IsPullback (pullback.lift (g ≫ pX) z ((Category.assoc _ _ _).trans HZ.w))
      (pullback.lift (g ≫ π) z (by rw [Category.assoc, ← H.w, HZ.w]))
      (pullback.snd f t) (pullback.snd b t) := by
    refine (IsPullback.of_right (h₁₂ := pullback.fst b t) ?_ (by simp)
      (IsPullback.of_hasPullback b t)).flip
    rw [pullback.lift_fst, ← pullback.condition]
    exact HZ.pullback_lift.flip.paste_horiz H.flip
  refine HP.subsingleton_cohomology_one_ker_inf_ker
    (x₀ := pullback.lift (t ≫ x₀) (𝟙 _) (by simp [hx₀]))
    (b₀ := pullback.lift (t ≫ b₀) (𝟙 _) (by simp [hb₀])) ?_ ?_ ?_ ?_
  · apply pullback.hom_ext <;> simp [sX', hsX]
  · apply pullback.hom_ext <;> simp [sX', hsXb, pullback.condition_assoc]
  · apply pullback.hom_ext <;> simp [sB', hsB]
  · apply pullback.hom_ext <;> simp [sB', hsBx, pullback.condition_assoc]

end CategoryTheory.IsPullback
