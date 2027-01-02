/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

/-!
# Effective Cartier divisors from nonzero sections

A nonzero functional on a line bundle on an integral scheme identifies that line bundle
with an effective Cartier ideal. Applying this to evaluation at a nonzero section `s` of `L`
shows that the zero ideal sheaf of `s` is effective Cartier
(`InvertibleSheaf.isEffectiveCartier_zeroIdealSheaf`): its zero divisor `D` has `𝒪_X(-D)` of
class `L⁻¹` (`InvertibleSheaf.mk_toInvertibleSheaf_zeroIdealSheaf`). This construction also
works on singular integral schemes; it does not require a Weil divisor theory or regular
local rings. It supplies effective divisors for the degree and positivity theory of curves.

Conversely, every effective Cartier divisor `D` with `𝒪_X(-D)` of class `L⁻¹` is the zero scheme
of a section of `L` (`InvertibleSheaf.exists_zeroIdealSheaf_eq`, on any scheme), and two sections
of `L` on an integral scheme have the same zero scheme exactly when they differ by a global unit
(`InvertibleSheaf.zeroIdealSheaf_eq_zeroIdealSheaf_iff`). Together with
`InvertibleSheaf.exists_ne_zero_zeroIdealSheaf_eq_iff`, this identifies the effective Cartier
divisors in the class of `L` with the nonzero sections of `L` up to global units: the complete
linear system of `L`, as in Hartshorne, Proposition II.7.7.

More generally, if a map `φ : L₁ ⟶ L₂` of line bundles, twisted by the dual of `L₂` into the
structure sheaf, has an effective Cartier image ideal `I`, then `L₁ ⊗ L₂^∨ ≅ I` and
`L₂ ≅ L₁ ⊗ I^∨`. Conversely, an isomorphism `L₁ ⊗ L₂^∨ ≅ I` produces a map with
twisted image ideal `I` (`InvertibleSheaf.exists_imageIdealSheaf_twistedToUnit_eq_of_iso`).

## References

* The Stacks Project, Section 31.14, *Effective Cartier divisors and invertible sheaves*,
  especially Lemma 31.14.10 (Tag 01X0).
* R. Hartshorne, *Algebraic Geometry*, Proposition II.7.7.
* The construction of a section cutting out a given divisor follows `exists_zeroDivisor_eq` in
  [QPainleve (Apache-2.0)][QPainleveZero].
* The isomorphisms for a twisted line-bundle map are adapted from
  [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Canonical.lean
[QPainleveZero]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/CartierDivisor/ZeroDivisor.lean
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (L : InvertibleSheaf X)
  (φ : L.obj ⟶ 𝟙_ X.Modules)

/-- The image of an embedding of a line bundle in the structure sheaf is an effective
Cartier ideal. This statement works on arbitrary schemes. -/
theorem isEffectiveCartier_imageIdealSheaf [Mono φ] : φ.imageIdealSheaf.IsEffectiveCartier := by
  have := (SheafOfModules.isInvertible X).prop_of_iso φ.imageIdealSheafIso L.property
  exact Scheme.IdealSheafData.isEffectiveCartier_of_isInvertible_sheaf _

/-- The effective Cartier ideal obtained from an embedded line bundle has the original
line-bundle class. -/
@[simp]
theorem mk_toInvertibleSheaf_imageIdealSheaf [Mono φ] :
    LineBundleClass.mk (L.isEffectiveCartier_imageIdealSheaf φ).toInvertibleSheaf =
      LineBundleClass.mk L := by
  apply LineBundleClass.mk_eq_mk_iff.mpr
  exact ⟨eqToIso (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj _) ≪≫
    φ.imageIdealSheafIso.symm⟩

/-- If a map from a line bundle `L` to the structure sheaf has an effective Cartier image ideal
`I`, then `I` has the class of `L`: the map is then an isomorphism onto `I`. No injectivity of
the map has to be assumed. -/
theorem mk_toInvertibleSheaf_of_imageIdealSheaf_eq {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (h : φ.imageIdealSheaf = I) :
    LineBundleClass.mk hI.toInvertibleSheaf = LineBundleClass.mk L := by
  subst h
  have := hI.isInvertible_sheaf
  -- An epimorphism of line bundles is an isomorphism.
  have : IsIso φ.toImageIdealSheaf := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible _
  rw [LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso hI.toInvertibleSheaf_obj ≪≫ (asIso φ.toImageIdealSheaf).symm⟩

section TwistedToUnit

variable {L₁ L₂ : InvertibleSheaf X} (ψ : L₁.obj ⟶ L₂.obj) {I : X.IdealSheafData}

/-- If the twist of a line-bundle map `ψ : L₁ ⟶ L₂` into the structure sheaf has the effective
Cartier image ideal `I`, its factorization through the image identifies `L₁ ⊗ L₂^∨` with `I`. -/
def tensorProductDualIsoOfImageIdealSheaf (hI : I.IsEffectiveCartier)
    (h : (twistedToUnit L₁ L₂ ψ).imageIdealSheaf = I) :
    (tensorProduct L₁ (dual L₂)).obj ≅ hI.toInvertibleSheaf.obj :=
  have : SheafOfModules.isInvertible X (twistedToUnit L₁ L₂ ψ).imageIdealSheaf.sheaf :=
    (h ▸ hI).isInvertible_sheaf
  have : IsIso (twistedToUnit L₁ L₂ ψ).toImageIdealSheaf :=
    Scheme.Modules.Hom.isIso_of_epi_of_isInvertible _
  asIso (twistedToUnit L₁ L₂ ψ).toImageIdealSheaf ≪≫
    eqToIso ((congrArg Scheme.IdealSheafData.sheaf h).trans hI.toInvertibleSheaf_obj.symm)

/-- The isomorphism `tensorProductDualIsoOfImageIdealSheaf` followed by the inclusion of the
ideal into the structure sheaf is the twist of `ψ`. -/
@[simp]
lemma tensorProductDualIsoOfImageIdealSheaf_hom_sheafιUnit (hI : I.IsEffectiveCartier)
    (h : (twistedToUnit L₁ L₂ ψ).imageIdealSheaf = I) :
    (tensorProductDualIsoOfImageIdealSheaf ψ hI h).hom ≫ eqToHom hI.toInvertibleSheaf_obj ≫
        I.sheafιUnit =
      twistedToUnit L₁ L₂ ψ := by
  subst h
  simp only [tensorProductDualIsoOfImageIdealSheaf, Iso.trans_hom, asIso_hom, eqToIso.hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Scheme.IdealSheafData.sheafιUnit_def, Scheme.Modules.Hom.toImageIdealSheaf_ι]

/-- If the twist of a line-bundle map `ψ : L₁ ⟶ L₂` into the structure sheaf has the effective
Cartier image ideal `I`, then `L₂` is `L₁` tensored with the dual of `I`. -/
def isoTensorProductDualOfImageIdealSheaf (hI : I.IsEffectiveCartier)
    (h : (twistedToUnit L₁ L₂ ψ).imageIdealSheaf = I) :
    L₂.obj ≅ (tensorProduct L₁ (dual hI.toInvertibleSheaf)).obj := by
  let I' := hI.toInvertibleSheaf
  let e : L₁.obj ⊗ (dual L₂).obj ≅ I'.obj :=
    (tensorProductObjIso L₁ (dual L₂)).symm ≪≫ tensorProductDualIsoOfImageIdealSheaf ψ hI h
  let t₂ := tensorRightDualEquivalence L₂
  let tI := tensorRightDualEquivalence I'
  have h₂ : (t₂.functor ⋙ t₂.inverse).obj L₁.obj = (L₁.obj ⊗ (dual L₂).obj) ⊗ L₂.obj := by
    simp only [t₂, Functor.comp_obj, tensorRightDualEquivalence_functor,
      tensorRightDualEquivalence_inverse, Functor.flip_obj_obj, curriedTensor_obj_obj]
  have hI' : (tI.inverse ⋙ tI.functor).obj L₂.obj = (L₂.obj ⊗ I'.obj) ⊗ (dual I').obj := by
    simp only [tI, Functor.comp_obj, tensorRightDualEquivalence_functor,
      tensorRightDualEquivalence_inverse, Functor.flip_obj_obj, curriedTensor_obj_obj]
  let e' : L₁.obj ≅ L₂.obj ⊗ I'.obj :=
    t₂.unitIso.app L₁.obj ≪≫ eqToIso h₂ ≪≫ (tensorRight L₂.obj).mapIso e ≪≫ β_ I'.obj L₂.obj
  exact (tI.counitIso.app L₂.obj).symm ≪≫ eqToIso hI' ≪≫
    (tensorRight (dual I').obj).mapIso e'.symm ≪≫ (tensorProductObjIso L₁ (dual I')).symm

end TwistedToUnit

/-- Two twisted maps with the same effective Cartier image ideal differ by an isomorphism. -/
theorem exists_iso_comp_eq_of_imageIdealSheaf_twistedToUnit_eq {Y : Scheme.{u}}
    (A A' B : InvertibleSheaf Y) (a : A.obj ⟶ B.obj) (a' : A'.obj ⟶ B.obj)
    (h : (A.twistedToUnit B a).imageIdealSheaf = (A'.twistedToUnit B a').imageIdealSheaf)
    (hI : (A.twistedToUnit B a).imageIdealSheaf.IsEffectiveCartier) :
    ∃ e : A.obj ≅ A'.obj, e.hom ≫ a' = a := by
  let i := InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf a hI rfl
  let i' := InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf a' hI h.symm
  let c := InvertibleSheaf.tensorProductObjIso A B.dual
  let c' := InvertibleSheaf.tensorProductObjIso A' B.dual
  let F := tensorRight B.dual.obj
  let e₀ : F.obj A.obj ≅ F.obj A'.obj := c.symm ≪≫ i ≪≫ i'.symm ≪≫ c'
  let e := F.preimageIso e₀
  refine ⟨e, F.map_injective ?_⟩
  have hcompat : (i ≪≫ i'.symm).hom ≫ A'.twistedToUnit B a' = A.twistedToUnit B a := by
    have hi' : i'.hom ≫ eqToHom hI.toInvertibleSheaf_obj ≫
        (A.twistedToUnit B a).imageIdealSheaf.sheafιUnit = A'.twistedToUnit B a' :=
      InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf_hom_sheafιUnit a' hI h.symm
    rw [← hi']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    exact InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf_hom_sheafιUnit a hI rfl
  apply (cancel_mono (InvertibleSheaf.evaluationDualIso B).hom).mp
  apply (cancel_epi c.hom).mp
  rw [Functor.map_comp, show F.map e.hom = e₀.hom from Functor.map_preimage _ _]
  -- Use the same composite as in the formula for the map to the unit sheaf.
  change c.hom ≫ (e₀.hom ≫ F.map a') ≫ (InvertibleSheaf.evaluationDualIso B).hom =
    c.hom ≫ F.map a ≫ (InvertibleSheaf.evaluationDualIso B).hom
  have ha : A.twistedToUnit B a = c.hom ≫ F.map a ≫ (InvertibleSheaf.evaluationDualIso B).hom :=
    InvertibleSheaf.twistedToUnit_def A B a
  have ha' : A'.twistedToUnit B a' =
      c'.hom ≫ F.map a' ≫ (InvertibleSheaf.evaluationDualIso B).hom :=
    InvertibleSheaf.twistedToUnit_def A' B a'
  have he : (i ≪≫ i'.symm).hom ≫ (c'.hom ≫ F.map a' ≫ (InvertibleSheaf.evaluationDualIso B).hom) =
      c.hom ≫ F.map a ≫ (InvertibleSheaf.evaluationDualIso B).hom :=
    (congrArg ((i ≪≫ i'.symm).hom ≫ ·) ha'.symm).trans (hcompat.trans ha)
  simpa only [e₀, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] using he

/-- If the tensor product of `A` and the dual of `B` is isomorphic to the ideal sheaf of `I`,
some map from `A` to `B` has twisted image ideal `I`. -/
theorem exists_imageIdealSheaf_twistedToUnit_eq_of_iso (A B : InvertibleSheaf X)
    {I : X.IdealSheafData} (e : (A.tensorProduct B.dual).obj ≅ I.sheaf) :
    ∃ ψ : A.obj ⟶ B.obj, (A.twistedToUnit B ψ).imageIdealSheaf = I := by
  let c := tensorProductObjIso A B.dual
  let v := evaluationDualIso B
  let q : (tensorRight B.dual.obj).obj A.obj ⟶ (tensorRight B.dual.obj).obj B.obj :=
    c.inv ≫ e.hom ≫ I.sheafιUnit ≫ v.inv
  let ψ := (tensorRight B.dual.obj).preimage q
  have hq : (tensorRight B.dual.obj).map ψ = q := Functor.map_preimage _ _
  have heq : A.twistedToUnit B ψ = e.hom ≫ I.sheafιUnit := by
    calc
      A.twistedToUnit B ψ = c.hom ≫ (tensorRight B.dual.obj).map ψ ≫ v.hom :=
        twistedToUnit_def A B ψ
      _ = e.hom ≫ I.sheafιUnit := by rw [hq]; simp [q]
  exact ⟨ψ, by rw [heq, Scheme.Modules.Hom.imageIdealSheaf_comp_iso _ e,
    Scheme.IdealSheafData.sheafιUnit_def, Scheme.IdealSheafData.imageIdealSheaf_sheafι]⟩

/-- Every effective Cartier ideal `I` whose ideal sheaf, the line bundle `𝒪_X(-D)` of the divisor
`D` it cuts out, has class `L⁻¹` is the zero ideal sheaf of a section of `L`. No integrality is
needed. -/
theorem exists_zeroIdealSheaf_eq {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (h : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) :
    ∃ s : Γ(L.obj, ⊤), L.zeroIdealSheaf s = I := by
  rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  have := hI.isInvertible_sheaf
  -- The dual of `L` is identified with `I`, and hence embedded in `𝒪_X`.
  let e' : (ihom L.obj).obj (𝟙_ X.Modules) ≅ I.sheaf :=
    (eqToIso (dual_obj L)).symm ≪≫ e.symm ≪≫ eqToIso hI.toInvertibleSheaf_obj
  refine ⟨L.evaluationEquiv.symm (e'.hom ≫ I.sheafιUnit), ?_⟩
  rw [zeroIdealSheaf_def, Equiv.apply_symm_apply,
    Scheme.Modules.Hom.imageIdealSheaf_comp_iso, Scheme.IdealSheafData.sheafιUnit_def,
    Scheme.IdealSheafData.imageIdealSheaf_sheafι]

/-- If the zero ideal sheaf of a section of `L` is the effective Cartier ideal `I`, then `I` has
class `L⁻¹`. No integrality is needed. -/
theorem mk_toInvertibleSheaf_of_zeroIdealSheaf_eq {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    {s : Γ(L.obj, ⊤)} (h : L.zeroIdealSheaf s = I) :
    LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
  rw [← L.imageIdealSheaf_sectionFunctional] at h
  rw [L.dual.mk_toInvertibleSheaf_of_imageIdealSheaf_eq _ hI h, LineBundleClass.inv_mk]

variable [IsIntegral X]

/-- On an integral scheme, the zero scheme of a nonzero section of a line bundle is an effective
Cartier divisor. -/
theorem isEffectiveCartier_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    (L.zeroIdealSheaf s).IsEffectiveCartier := by
  have := L.mono_sectionFunctional hs
  simpa only [L.imageIdealSheaf_sectionFunctional] using
    L.dual.isEffectiveCartier_imageIdealSheaf (L.sectionFunctional s)

/-- On an integral scheme, the ideal sheaf of the zero divisor `Z(s)` of a nonzero section `s` of
`L` has the class of `L⁻¹`: that is, `𝒪_X(Z(s)) ≅ L`. -/
theorem mk_toInvertibleSheaf_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    LineBundleClass.mk (L.isEffectiveCartier_zeroIdealSheaf hs).toInvertibleSheaf =
      (LineBundleClass.mk L)⁻¹ :=
  L.mk_toInvertibleSheaf_of_zeroIdealSheaf_eq _ rfl

/-- A nonzero section of a line bundle on an integral scheme gives an effective Cartier
ideal whose associated line-bundle class is the inverse of the original class. -/
theorem exists_isEffectiveCartier_of_ne_zero (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ :=
  ⟨_, L.isEffectiveCartier_zeroIdealSheaf hs, L.mk_toInvertibleSheaf_zeroIdealSheaf hs⟩

/-- On an integral scheme, the zero schemes of nonzero sections of `L` are exactly the effective
Cartier divisors `D` with `𝒪_X(-D)` of class `L⁻¹`. -/
theorem exists_ne_zero_zeroIdealSheaf_eq_iff (I : X.IdealSheafData) :
    (∃ s ≠ 0, L.zeroIdealSheaf s = I) ↔ ∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
  refine ⟨?_, fun ⟨hI, h⟩ ↦ ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨L.isEffectiveCartier_zeroIdealSheaf hs, L.mk_toInvertibleSheaf_zeroIdealSheaf hs⟩
  obtain ⟨s, rfl⟩ := L.exists_zeroIdealSheaf_eq hI h
  refine ⟨s, fun hs ↦ ?_, rfl⟩
  rw [hs, zeroIdealSheaf_zero] at hI
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact hI.stalkIdeal_ne_bot x (Scheme.IdealSheafData.stalkIdeal_bot x)

end

/-- The image ideal of a line-bundle functional pulls back to an effective Cartier divisor
if the pulled-back functional is monic. -/
theorem isEffectiveCartier_comap_imageIdealSheaf {X Y : Scheme.{u}}
    (L : InvertibleSheaf Y) (j : X ⟶ Y) (φ : L.obj ⟶ 𝟙_ Y.Modules)
    [Mono ((Scheme.Modules.pullback j).map φ)] :
    (φ.imageIdealSheaf.comap j).IsEffectiveCartier := by
  rw [← Scheme.Modules.Hom.imageIdealSheaf_pullback φ j]
  let L' : InvertibleSheaf X := ⟨(Scheme.Modules.pullback j).obj L.obj, inferInstance⟩
  let a := (Scheme.Modules.pullback j).map φ ≫ (Scheme.Modules.pullbackObjUnitIso j).hom
  exact L'.isEffectiveCartier_imageIdealSheaf a

/-- The zero ideal of a line-bundle morphism pulls back to an effective Cartier divisor
when the pulled-back morphism is monic. -/
theorem isEffectiveCartier_comap_imageIdealSheaf_twistedToUnit {X Y : Scheme.{u}}
    (A : InvertibleSheaf Y) (j : X ⟶ Y) (B : InvertibleSheaf Y)
    (a : A.obj ⟶ B.obj) [ha : Mono ((Scheme.Modules.pullback j).map a)] :
    ((twistedToUnit A B a).imageIdealSheaf.comap j).IsEffectiveCartier := by
  have := A.mono_pullback_map_twistedToUnit j B a
  exact (tensorProduct A B.dual).isEffectiveCartier_comap_imageIdealSheaf j (twistedToUnit A B a)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
