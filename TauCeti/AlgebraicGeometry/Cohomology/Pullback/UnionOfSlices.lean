/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.IdealSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import Mathlib.Algebra.Field.Equiv

/-!
# The ideal of the two slices of a product has no first cohomology on fibres

Let `X` and `B` be schemes over a scheme `S`, with sections `x₀` and `b₀`, such that the two slices
`X × {b₀}` and `{x₀} × B` of `P = X ×_S B` are closed immersions, and let `I` be the ideal sheaf on
`P` of their union. Let `Spec K ⟶ S` be a morphism from the spectrum of a field such that the fibre
`X_K` is quasi-compact and quasi-separated and the fibres `X_K` and `B_K` have only constant global
functions. Then the inverse image `I_K` of `I` in `P_K = P ×_S Spec K` satisfies `H¹(P_K, I_K) = 0`
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_comap_ker_inf_ker`). For `X` and `B` proper
over `S` with geometrically reduced and geometrically connected fibres this applies to every `K`;
in general nothing is asked of the other fibres. For `S = Spec K` it is the vanishing of `H¹(P, I)`
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_ker_inf_ker`), where the slices are
automatically closed immersions.

The two slices meet in a copy of `S`, which is flat over `S`, so the formation of `I` commutes with
base change (`AlgebraicGeometry.Scheme.IdealSheafData.comap_inf_of_isPullback`), and we may assume
that `S = Spec K`. By the exact sequence `Γ(P, 𝒪) → Γ(V(I), 𝒪) → H¹(P, I) → H¹(P, 𝒪)` there are
then two points. All functions on the connected union `V(I)` are constants, so the first map is
surjective. A class in the image of `H¹(P, I)` restricts to zero on both slices, and a class in
`H¹(P, 𝒪)` with this property is zero
(`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero`).

In families the ideal sheaf is first pulled back as a module. Let `T` be a scheme over `S`, and
let `J` be the inverse image of `I` in `P ×_S T`. If `V(J)` is flat over `T`, for instance if `X`
and `B` are flat over `S`, then the pullback of `J` to the fibre over a point `Spec K ⟶ T` is the
ideal sheaf `I_K`, so its first cohomology vanishes under the same conditions on the fibre
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_pullback_comap_ker_inf_ker`).

This vanishing is used in the local step of the theorem of the cube. Suppose that `X` and `B` are
moreover proper and flat over `S`, and let `L` be a line bundle on the base change of `P` to a
Noetherian local scheme over `S` that is trivial on the closed fibre. The union of the slices is
flat over `S` (`CategoryTheory.IsPullback.flat_ker_inf_ker_subschemeι_comp`), so `L ⊗ I` is flat
over the base and restricts to `I_K` on the closed fibre, whose first cohomology vanishes. Hence the
first cohomology of `L ⊗ I` vanishes, and a trivialization of `L` on the union of the two faces
lifts to a section of `L` over the whole family. Triviality on the closed fibre cannot be omitted: a
line bundle on `X ×_K B` that is trivial on both slices need not be trivial.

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
`B` be schemes over a field `K` with only constant global functions, for instance proper and
geometrically integral, with `X` quasi-compact and quasi-separated and with rational points `x₀` and
`b₀`, and let `P = X ×_K B`. Then `H¹(P, I) = 0` for the ideal `I` of the union of the slices
`sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)`. -/
theorem subsingleton_cohomology_one_ker_inf_ker {X B P : Scheme.{u}} {pX : P ⟶ X}
    {π : P ⟶ B} {f : X ⟶ Spec (.of K)} {b : B ⟶ Spec (.of K)} (H : IsPullback pX π f b)
    [QuasiCompact f] [QuasiSeparated f] [IsIso f.appTop] [IsIso b.appTop]
    {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : Spec (.of K) ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) :
    Subsingleton (Cohomology (sX.ker ⊓ sB.ker).sheaf 1) := by
  -- `B ⟶ Spec K` is flat and surjective, hence an epimorphism, so `x₀` is a rational point.
  have : Surjective b := ⟨fun s ↦ ⟨b₀ s, Subsingleton.elim _ _⟩⟩
  have : Epi b := Flat.epi_of_flat_of_surjective b
  have hx₀ := H.flip.toCommSq.section_comp_eq_id_of_slice hsB hsBx
  have := epi_of_epi_fac hx₀
  have hb₀ := H.toCommSq.section_comp_eq_id_of_slice hsX hsXb
  -- Rational points are closed, and the slices are base changes of `b₀` and `x₀`.
  have : IsClosedImmersion x₀ := isClosedImmersion_of_comp_eq_id f x₀ hx₀
  have : IsClosedImmersion b₀ := isClosedImmersion_of_comp_eq_id b b₀ hb₀
  have : IsClosedImmersion sX :=
    MorphismProperty.of_isPullback (H.flip.of_sections hb₀ hsX hsXb).flip inferInstance
  have : IsClosedImmersion sB :=
    MorphismProperty.of_isPullback (H.of_sections hx₀ hsB hsBx).flip inferInstance
  have : IsIso π.appTop :=
    TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop H ⊤
  have : IsIso (pX ≫ f).appTop := by
    rw [H.w, Scheme.Hom.comp_appTop]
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
  exact H.eq_zero_of_cohomologyPullback_eq_zero (ConcreteCategory.bijective_of_isIso f.appTop).2
    (ConcreteCategory.bijective_of_isIso b.appTop).2 hsX hsXb hsB
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sX inf_le_left 1 c)
    (Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero _ sB inf_le_right 1 c)

/-- **The ideal of the union of the two slices of a product has no first cohomology on the fibres.**
Let `X` and `B` be schemes over a scheme `S` with sections `x₀` and `b₀`, and let `P = X ×_S B`.
Suppose that the slices `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` are closed immersions, as they are
if `X` and `B` are separated over `S`, and let `I` be the ideal of their union. Let `Spec K ⟶ S` be
a morphism from the spectrum of a field such that the fibre of `X` is quasi-compact and
quasi-separated and the fibres of `X` and `B` have only constant global functions, for instance
proper, geometrically reduced and geometrically connected fibres. If `Z` is the fibre of `P`, then
`H¹(Z, I_Z) = 0` for the inverse image `I_Z` of `I`. -/
theorem subsingleton_cohomology_one_comap_ker_inf_ker {S X B P : Scheme.{u}} {pX : P ⟶ X}
    {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S} (H : IsPullback pX π f b)
    {sX : X ⟶ P} [IsClosedImmersion sX] (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B}
    (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} [IsClosedImmersion sB] (hsB : sB ≫ π = 𝟙 B)
    {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    {t : Spec (.of K) ⟶ S} [QuasiCompact (pullback.snd f t)] [QuasiSeparated (pullback.snd f t)]
    [IsIso (pullback.snd f t).appTop] [IsIso (pullback.snd b t).appTop] {Z : Scheme.{u}} {g : Z ⟶ P}
    {z : Z ⟶ Spec (.of K)} (HZ : IsPullback g z (pX ≫ f) t) :
    Subsingleton (Cohomology ((sX.ker ⊓ sB.ker).comap g).sheaf 1) := by
  have := epi_of_epi_fac hx₀
  have hb₀ := H.toCommSq.section_comp_eq_id_of_slice hsX hsXb
  have hsBf : sB ≫ pX ≫ f = b := by rw [H.w, reassoc_of% hsB]
  let sX' : pullback f t ⟶ Z :=
    (IsPullback.of_hasPullback f t).baseChangeMap HZ sX (by rw [reassoc_of% hsX])
  let sB' : pullback b t ⟶ Z := (IsPullback.of_hasPullback b t).baseChangeMap HZ sB hsBf
  have HX : IsPullback sX' (pullback.fst f t) g sX :=
    ((IsPullback.of_hasPullback f t).isPullback_baseChangeMap HZ _).flip
  have HB : IsPullback sB' (pullback.fst b t) g sB :=
    ((IsPullback.of_hasPullback b t).isPullback_baseChangeMap HZ _).flip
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

/-- **The pullback to a fibre of the ideal of the union of the two slices has no first cohomology.**
Let `X` and `B` be schemes over a scheme `S` with sections `x₀` and `b₀`, let `P = X ×_S B`, and
suppose that the slices `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` are closed immersions. Let
`Q = P ×_S T` for a scheme `T` over `S`, and let `J` be the inverse image in `Q` of the ideal of the
union of the slices, such that `V(J)` is flat over `T`, as it is if `X` and `B` are flat over `S`.
Let `Spec K ⟶ T` be a morphism from the spectrum of a field such that the fibre of `X` is
quasi-compact and quasi-separated and the fibres of `X` and `B` have only constant global functions.
If `g : Z ⟶ Q` is the fibre of `Q`, then `H¹(Z, g^* J) = 0`, where `g^* J` is the pullback of `J`
as a module. -/
theorem subsingleton_cohomology_one_pullback_comap_ker_inf_ker {S X B P T Q : Scheme.{u}}
    {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S} (H : IsPullback pX π f b)
    {sX : X ⟶ P} [IsClosedImmersion sX] (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B}
    (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} [IsClosedImmersion sB] (hsB : sB ≫ π = 𝟙 B)
    {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    {t : T ⟶ S} {q : Q ⟶ P} {r : Q ⟶ T} (HQ : IsPullback q r (pX ≫ f) t)
    [Flat (((sX.ker ⊓ sB.ker).comap q).subschemeι ≫ r)] {φ : Spec (.of K) ⟶ T}
    [QuasiCompact (pullback.snd f (φ ≫ t))] [QuasiSeparated (pullback.snd f (φ ≫ t))]
    [IsIso (pullback.snd f (φ ≫ t)).appTop] [IsIso (pullback.snd b (φ ≫ t)).appTop]
    {Z : Scheme.{u}} {g : Z ⟶ Q} {z : Z ⟶ Spec (.of K)} (HZ : IsPullback g z r φ) :
    Subsingleton (Cohomology
      ((Scheme.Modules.pullback g).obj ((sX.ker ⊓ sB.ker).comap q).sheaf) 1) := by
  -- Since `V(J)` is flat over `T`, the pullback of `J` to the fibre is an ideal sheaf.
  have := ((sX.ker ⊓ sB.ker).comap q).isIso_pullbackSheafHom_of_isPullback HZ
  refine (Scheme.Modules.subsingleton_cohomology_congr
    (asIso (((sX.ker ⊓ sB.ker).comap q).pullbackSheafHom g)) 1).2 ?_
  rw [← Scheme.IdealSheafData.comap_comp]
  exact H.subsingleton_cohomology_one_comap_ker_inf_ker hsX hsXb hsB hsBx hx₀ (HZ.paste_horiz HQ)

end CategoryTheory.IsPullback
