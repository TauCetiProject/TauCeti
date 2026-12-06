/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

/-!
# Effective Cartier divisors from nonzero sections

A nonzero functional on a line bundle on an integral scheme identifies that line bundle
with an effective Cartier ideal. Applying this to evaluation at a nonzero section `s` of `L`
shows that the zero ideal sheaf of `s` is effective Cartier
(`InvertibleSheaf.isEffectiveCartier_zeroIdealSheaf`): its zero divisor `D` has `𝒪_X(-D)` of
class `L⁻¹` (`InvertibleSheaf.mk_toInvertibleSheaf_zeroIdealSheaf`). This construction also
works on singular integral schemes; it does not require a Weil divisor theory or regular
local rings. It supplies effective divisors for the degree and positivity theory of curves.

More generally, if a map `φ : L₁ ⟶ L₂` of line bundles, twisted by the dual of `L₂` into the
structure sheaf, has an effective Cartier image ideal `I`, then `L₁ ⊗ L₂^∨ ≅ I` and
`L₂ ≅ L₁ ⊗ I^∨`.

## References

* The Stacks Project, Section 31.14, *Effective Cartier divisors and invertible sheaves*,
  especially Lemma 31.14.10 (Tag 01X0).
* The isomorphisms for a twisted line-bundle map are adapted from
  [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Canonical.lean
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

variable [IsIntegral X]

/-- On an integral scheme, evaluation at a nonzero section `s` embeds the dual line bundle in the
structure sheaf, with image the zero ideal sheaf of `s`. -/
private theorem exists_mono_imageIdealSheaf_eq_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    ∃ φ : (dual L).obj ⟶ 𝟙_ X.Modules, Mono φ ∧ φ.imageIdealSheaf = L.zeroIdealSheaf s := by
  let φ₀ := (Scheme.Modules.dualHomUnitEquiv L.obj).symm (L.obj.unitHomEquivTop.symm s)
  have hφ₀ : φ₀ ≠ 0 := by
    intro hz
    have hrec := congrArg L.obj.unitHomEquivTop
      ((Scheme.Modules.dualHomUnitEquiv L.obj).apply_symm_apply (L.obj.unitHomEquivTop.symm s))
    apply hs
    calc
      s = L.obj.unitHomEquivTop (Scheme.Modules.dualHomUnitEquiv L.obj φ₀) :=
        (hrec.trans (L.obj.unitHomEquivTop.apply_symm_apply s)).symm
      _ = 0 := by
        simp only [hz, Scheme.Modules.dualHomUnitEquiv_zero, Scheme.Modules.unitHomEquivTop_zero]
  have himage : φ₀.imageIdealSheaf = L.zeroIdealSheaf s := by
    ext U : 2
    rw [zeroIdealSheaf_ideal]
    exact Scheme.Modules.Hom.imageIdealSheaf_ideal _ _
  -- `dual_obj` compares the bundled dual with the internal Hom used by evaluation.
  let e : (dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) := eqToIso (dual_obj L)
  have hφ : e.hom ≫ φ₀ ≠ 0 := fun hz ↦ hφ₀ ((Limits.comp_eq_zero_iff_of_epi e.hom).mp hz)
  exact ⟨_, (dual L).mono_of_ne_zero_to_unit _ hφ,
    (Scheme.Modules.Hom.imageIdealSheaf_comp_iso φ₀ e).trans himage⟩

/-- On an integral scheme, the zero scheme of a nonzero section of a line bundle is an effective
Cartier divisor. -/
theorem isEffectiveCartier_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    (L.zeroIdealSheaf s).IsEffectiveCartier := by
  obtain ⟨φ, _, h⟩ := L.exists_mono_imageIdealSheaf_eq_zeroIdealSheaf hs
  exact h ▸ (dual L).isEffectiveCartier_imageIdealSheaf φ

/-- On an integral scheme, the ideal sheaf of the zero divisor `Z(s)` of a nonzero section `s` of
`L` has the class of `L⁻¹`: that is, `𝒪_X(Z(s)) ≅ L`. -/
theorem mk_toInvertibleSheaf_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    LineBundleClass.mk (L.isEffectiveCartier_zeroIdealSheaf hs).toInvertibleSheaf =
      (LineBundleClass.mk L)⁻¹ := by
  obtain ⟨φ, _, h⟩ := L.exists_mono_imageIdealSheaf_eq_zeroIdealSheaf hs
  -- The class of an effective Cartier divisor depends only on its ideal sheaf.
  have key : ∀ (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier), φ.imageIdealSheaf = J →
      LineBundleClass.mk hJ.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
    rintro _ _ rfl
    rw [mk_toInvertibleSheaf_imageIdealSheaf, LineBundleClass.inv_mk]
  exact key _ _ h

/-- A nonzero section of a line bundle on an integral scheme gives an effective Cartier
ideal whose associated line-bundle class is the inverse of the original class. -/
theorem exists_isEffectiveCartier_of_ne_zero (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ :=
  ⟨_, L.isEffectiveCartier_zeroIdealSheaf hs, L.mk_toInvertibleSheaf_zeroIdealSheaf hs⟩

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
