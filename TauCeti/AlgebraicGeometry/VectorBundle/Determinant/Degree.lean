/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Length
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.FittingIdeal.ExteriorPower

/-!
# The degree of the determinant of a vector bundle on a curve

On a proper integral curve `X` over a field `k`, possibly singular, the degree of a vector bundle
`E` of constant rank `r` is the degree of its determinant `det E = ⋀ʳ E`:

  `deg E = deg det E`

(Stacks, Lemma 0DJ5), where `deg E = χ(X, E) - r · χ(X, 𝒪_X)` is
`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree` and the degree of the line bundle `det E` is
`InvertibleSheaf.eulerDegree`.

The proof compares both sides along monomorphisms. A monomorphism `φ : E ⟶ F` of vector bundles of
the same rank on a Noetherian integral scheme of dimension at most one is an isomorphism at the
generic point, so its cokernel is supported on finitely many points
(`FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel`). Its top exterior power
`⋀ʳ φ : det E ⟶ det F` is again a monomorphism, since over a domain the top exterior power of an
injective map of free modules of the same rank is injective
(`FiniteLocallyFreeSheaf.FixedRank.mono_determinant_map_hom`), and its cokernel has the same
Euler characteristic as that of `φ` (`Scheme.Modules.eulerCharBelow_cokernel_exteriorPower_top`).
So both `deg` and `deg ∘ det` increase by `χ(X, F ⧸ E)` along `φ`
(`FiniteLocallyFreeSheaf.FixedRank.eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel`),
and their difference `deg det E - deg E` is the same for `E` and `F`.

For an effective Cartier divisor `D` the inclusion `E(-D) ⟶ E` is such a monomorphism. Writing a
line bundle `L` as `𝒪_X(D₁ - D₂)` with `D₁` and `D₂` effective, the twists `(E ⊗ L)(-D₁)` and
`E(-D₂)` are isomorphic, so `deg det - deg` takes the same value on `E` and on `E ⊗ L`. Finally some
twist `E ⊗ L` contains the trivial bundle `𝒪_X^r`
(`FiniteLocallyFreeSheaf.FixedRank.exists_mono_free_twist_finite_support`), on which both degrees
vanish.

## Main declarations

* `FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel`: on a Noetherian integral scheme
  of dimension at most one, a monomorphism of vector bundles of the same rank has finitely
  supported cokernel;
* `FiniteLocallyFreeSheaf.FixedRank.mono_determinant_map_hom`: when the local rings are domains,
  the determinant of a monomorphism of vector bundles of constant rank is a monomorphism;
* `FiniteLocallyFreeSheaf.FixedRank.eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel`:
  on a proper integral curve, `deg det F = deg det E + χ(X, F ⧸ E)` for a monomorphism `E ⟶ F` of
  vector bundles of constant rank `r`;
* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_obj`:
  `deg E = deg det E` on a proper integral curve.

## References

* [The Stacks Project, Lemma 33.44.8, Tag 0DJ5](https://stacks.math.columbia.edu/tag/0DJ5): the
  degree of a vector bundle is the degree of its determinant.
* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme.Modules

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- **Monomorphisms of vector bundles of the same rank on a curve.** On a Noetherian integral scheme
of dimension at most one, a monomorphism `f : E ⟶ F` of vector bundles with the same rank at the
generic point is an isomorphism away from finitely many points: at the generic point it is an
injective map of vector spaces of the same finite dimension over the function field, so the
coherent sheaf `F ⧸ E` vanishes there. -/
theorem finite_setOf_nontrivial_stalk_cokernel [IsIntegral X] [TopologicalSpace.NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Mono f.hom]
    (hr : E.rank (genericPoint X) = F.rank (genericPoint X)) :
    {x : X | Nontrivial ((cokernel f.hom).presheaf.stalk x)}.Finite := by
  have : (cokernel f.hom).IsQuasicoherent := isQuasicoherent_cokernel f.hom
  have : (cokernel f.hom).IsFiniteType := isFiniteType_of_epi (cokernel.π f.hom)
  refine finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint (cokernel f.hom)
    (fun A ↦ finite_sections_of_isAffineOpen _ A.val A.property) hX
    (f.hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ ?_)
  -- The local ring at the generic point is the function field.
  let _ : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (f.hom.stalkₗ_injective_of_mono _)
  exact (E.finrank_stalk _).trans (hr.trans (F.finrank_stalk _).symm)

namespace FixedRank

variable {r : ℕ}

/-- **The determinant of a monomorphism is a monomorphism.** If the local rings of `X` are domains,
the top exterior power `⋀ʳ φ : det E ⟶ det F` of a monomorphism `φ : E ⟶ F` of vector bundles of
constant rank `r` is a monomorphism: on stalks it is the top exterior power of an injective map
between free modules of rank `r` over a domain. -/
theorem mono_determinant_map_hom [∀ x : X, IsDomain (X.presheaf.stalk x)] {E F : FixedRank X r}
    (φ : E ⟶ F) [Mono φ.hom.hom] : Mono ((determinant X r).map φ).hom := by
  let E₀ : X.Modules := (SheafOfModules.exteriorPower X.sheaf r).obj E.obj.obj
  let F₀ : X.Modules := (SheafOfModules.exteriorPower X.sheaf r).obj F.obj.obj
  let g : E₀ ⟶ F₀ := (SheafOfModules.exteriorPower X.sheaf r).map φ.hom.hom
  -- `determinant` is a lift of the exterior power, so its action on `φ` is `g`.
  suffices Mono g by
    have hid {A B : X.Modules} (h : A = B) : Mono (eqToHom h) := by subst h; infer_instance
    rw [determinant_map_hom]
    exact @mono_comp _ _ _ _ _ _ (hid _) _ (@mono_comp _ _ _ _ _ g this _ (hid _))
  refine Preadditive.mono_of_isZero_kernel _ ((isZero_iff_forall_subsingleton_stalk _).mpr
    fun x ↦ g.subsingleton_stalk_kernel_of_injective_stalkₗ ?_)
  let eE : E₀.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      ⋀[X.presheaf.stalk x]^r (E.obj.obj.presheaf.stalk x) := E.obj.obj.exteriorPowerStalkEquiv x r
  let eF : F₀.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      ⋀[X.presheaf.stalk x]^r (F.obj.obj.presheaf.stalk x) := F.obj.obj.exteriorPowerStalkEquiv x r
  have hnat : eF.toLinearMap ∘ₗ Hom.stalkₗ g x =
      exteriorPower.map r (φ.hom.hom.stalkₗ x) ∘ₗ eE.toLinearMap := by
    rw [Hom.stalkₗ_eq_stalkMapCommRing, Hom.stalkₗ_eq_stalkMapCommRing]
    exact E.obj.obj.exteriorPowerStalkEquiv_naturality x r φ.hom.hom
  have h : Function.Injective (exteriorPower.map r (φ.hom.hom.stalkₗ x) ∘ₗ eE.toLinearMap) :=
    (LinearMap.injective_exteriorPower_map_top ((E.obj.finrank_stalk x).trans (E.rank_apply x))
      ((F.obj.finrank_stalk x).trans (F.rank_apply x)) (φ.hom.hom.stalkₗ_injective_of_mono x)).comp
      eE.injective
  rw [← hnat, LinearMap.coe_comp] at h
  exact h.of_comp

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- **The degree of the determinant under a modification.** On a proper integral curve over `k`,
possibly singular, let `φ : E ⟶ F` be a monomorphism of vector bundles of constant rank `r`. Then
`deg det F = deg det E + χ(X, F ⧸ E)`: the cokernel of `⋀ʳ φ : det E ⟶ det F` has the same Euler
characteristic as the cokernel of `φ`, which is supported on finitely many points. -/
theorem eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel [X.IsCurveOver k]
    {E F : FixedRank X r} (φ : E ⟶ F) [Mono φ.hom.hom] :
    ((determinant X r).obj F).eulerDegree k =
      ((determinant X r).obj E).eulerDegree k + eulerCharBelow k X (cokernel φ.hom.hom) 2 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  -- Composing with transports along equalities of objects does not change a cokernel.
  have hcongr {A A' B B' : X.Modules} (h₁ : A' = A) (h₂ : B = B') (f : A ⟶ B) :
      eulerCharBelow k X (cokernel (eqToHom h₁ ≫ f ≫ eqToHom h₂)) 2 =
        eulerCharBelow k X (cokernel f) 2 := by
    subst h₁ h₂
    simp
  have := mono_determinant_map_hom φ
  -- The modification `det E ⟶ det F` of vector bundles of rank one.
  have h₁ : ((InvertibleSheaf.toFixedRankOne X).obj ((determinant X r).obj E)).obj.obj =
      ((determinant X r).obj E).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have h₂ : ((InvertibleSheaf.toFixedRankOne X).obj ((determinant X r).obj F)).obj.obj =
      ((determinant X r).obj F).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have h := vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k
    (TauCeti.cokernelSequence_shortExact
      (eqToHom h₁ ≫ ((determinant X r).map φ).hom ≫ eqToHom h₂.symm))
  rw [vectorBundleDegree_toFixedRankOne_obj, vectorBundleDegree_toFixedRankOne_obj, hcongr,
    determinant_map_hom] at h
  -- Its cokernel has the same Euler characteristic as that of `φ`.
  have hχ := eulerCharBelow_cokernel_exteriorPower_top k
    (Scheme.IsCurveOver.coheight_le_one (k := k)) φ.hom E.rank_apply F.rank_apply
    (finite_setOf_nontrivial_stalk_cokernel (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
      φ.hom ((E.rank_apply _).trans (F.rank_apply _).symm)) 1
  rw [FiniteLocallyFreeSheaf.exteriorPower_map_hom] at hχ
  rw [h]
  exact congrArg _ ((hcongr _ _ _).trans ((hcongr _ _ _).symm.trans hχ))

/-- Along a monomorphism `φ : E ⟶ F` of vector bundles of constant rank on a proper integral curve,
`deg det` and `deg` both increase by `χ(X, F ⧸ E)`, so their difference is unchanged. -/
private theorem eulerDegree_determinant_obj_sub_vectorBundleDegree_of_mono [X.IsCurveOver k]
    {E F : FixedRank X r} (φ : E ⟶ F) [Mono φ.hom.hom] :
    ((determinant X r).obj F).eulerDegree k - vectorBundleDegree k F =
      ((determinant X r).obj E).eulerDegree k - vectorBundleDegree k E := by
  rw [eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel k φ,
    vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k
      (TauCeti.cokernelSequence_shortExact φ.hom.hom)]
  ring

/-- On a proper integral curve, `deg det E - deg E` is unchanged by twisting `E` with a line bundle
`L`. Writing `[L] = [𝒪_X(D₁)] [𝒪_X(D₂)]⁻¹` with `D₁` and `D₂` effective, the twists
`(E ⊗ L)(-D₁)` and `E(-D₂)` are isomorphic, and they are subsheaves of `E ⊗ L` and of `E`. -/
private theorem eulerDegree_determinant_obj_sub_vectorBundleDegree_twist [X.IsCurveOver k]
    (E : FixedRank X r) (L : InvertibleSheaf X) :
    ((determinant X r).obj (E.twist L)).eulerDegree k - vectorBundleDegree k (E.twist L) =
      ((determinant X r).obj E).eulerDegree k - vectorBundleDegree k E := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  -- The difference is unchanged along the inclusions `F(-D) ⟶ F` for effective Cartier divisors.
  have htwist (F : FixedRank X r) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
      ((determinant X r).obj F).eulerDegree k - vectorBundleDegree k F =
        ((determinant X r).obj (F.twist hI.toInvertibleSheaf)).eulerDegree k -
          vectorBundleDegree k (F.twist hI.toInvertibleSheaf) := by
    have : Mono ((tensorLeft F.obj.obj).map I.sheafι) := by
      simpa using (I.shortExact_tensor_toPushforwardSubscheme F.obj.obj).mono_f
    have h : (F.twist hI.toInvertibleSheaf).obj.obj = F.obj.obj ⊗ I.sheaf := by
      rw [twist_obj_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    -- The inclusion `F(-D) = F ⊗ I ⟶ F ⊗ 𝒪_X ≅ F`.
    let ι : (F.twist hI.toInvertibleSheaf).obj.obj ⟶ F.obj.obj :=
      eqToHom h ≫ (tensorLeft F.obj.obj).map I.sheafι ≫
        (eqToIso (congrArg (F.obj.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫
          ρ_ F.obj.obj).hom
    have : Mono (ObjectProperty.homMk (ObjectProperty.homMk ι) :
        F.twist hI.toInvertibleSheaf ⟶ F).hom.hom := by
      rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
      infer_instance
    exact eulerDegree_determinant_obj_sub_vectorBundleDegree_of_mono k
      (ObjectProperty.homMk (ObjectProperty.homMk ι))
  obtain ⟨D₁, D₂, hD₁, hD₂, hD⟩ :=
    Scheme.CartierDivisor.exists_isEffective_toLineBundleClass_mul_inv_eq
      (Scheme.IsCurveOver.coheight_le_one (k := k)) (LineBundleClass.mk L)
  have hI₁ := hD₁.isEffectiveCartier_sectionsIdealSheaf
  have hI₂ := hD₂.isEffectiveCartier_sectionsIdealSheaf
  -- `L ⊗ 𝒪_X(-D₁) ≅ 𝒪_X(-D₂)`, hence `(E ⊗ L)(-D₁) ≅ E(-D₂)`.
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (show LineBundleClass.mk (InvertibleSheaf.tensorProduct L hI₁.toInvertibleSheaf) =
        LineBundleClass.mk hI₂.toInvertibleSheaf by
      rw [LineBundleClass.mk_tensorProduct, hD₁.mk_toInvertibleSheaf_sectionsIdealSheaf,
        hD₂.mk_toInvertibleSheaf_sectionsIdealSheaf, ← hD, mul_right_comm, mul_inv_cancel, one_mul])
  let e' := twistTensorProductIso E L _ ≪≫ twistCongr (Iso.refl E) (ObjectProperty.isoMk _ e)
  have : Mono e'.hom.hom.hom := inferInstanceAs (Mono
    ((toFiniteLocallyFree X r ⋙ (Scheme.Modules.isFiniteLocallyFree X).ι).mapIso e').hom)
  linear_combination htwist (E.twist L) hI₁ -
    eulerDegree_determinant_obj_sub_vectorBundleDegree_of_mono k e'.hom - htwist E hI₂

/-- **The degree of a vector bundle is the degree of its determinant** (Stacks, Lemma 0DJ5). On a
proper integral curve over `k`, possibly singular, a vector bundle `E` of constant rank `r` and its
determinant `det E = ⋀ʳ E` have the same degree. -/
theorem vectorBundleDegree_eq_eulerDegree_determinant_obj [X.IsCurveOver k] (E : FixedRank X r) :
    vectorBundleDegree k E = ((determinant X r).obj E).eulerDegree k := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  -- Some twist `E ⊗ L` contains `𝒪_X^r`, on which both degrees vanish.
  obtain ⟨L, ψ, _, -⟩ :=
    E.exists_mono_free_twist_finite_support (Scheme.IsCurveOver.coheight_le_one (k := k))
  have : Mono (ObjectProperty.homMk (ObjectProperty.homMk ψ) : free X r ⟶ E.twist L).hom.hom := by
    rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
    infer_instance
  have h := eulerDegree_determinant_obj_sub_vectorBundleDegree_of_mono k
    (ObjectProperty.homMk (ObjectProperty.homMk ψ) : free X r ⟶ E.twist L)
  rw [vectorBundleDegree_free, InvertibleSheaf.eulerDegree_congr k
    ((InvertibleSheaf.toFiniteLocallyFree X ⋙ (Scheme.Modules.isFiniteLocallyFree X).ι).mapIso
      (determinantFreeIso X r)), InvertibleSheaf.eulerDegree_trivial, sub_zero,
    eulerDegree_determinant_obj_sub_vectorBundleDegree_twist] at h
  linear_combination -h

end FixedRank

end FiniteLocallyFreeSheaf

end AlgebraicGeometry

end TauCeti
