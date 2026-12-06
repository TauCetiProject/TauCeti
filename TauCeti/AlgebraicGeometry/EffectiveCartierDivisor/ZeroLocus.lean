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
public import TauCeti.AlgebraicGeometry.LineBundle.Hom
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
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

Conversely, every effective Cartier divisor `D` with `𝒪_X(-D)` of class `L⁻¹` is the zero scheme
of a section of `L` (`InvertibleSheaf.exists_zeroIdealSheaf_eq`, on any scheme), and two sections
of `L` on an integral scheme have the same zero scheme exactly when they differ by a global unit
(`InvertibleSheaf.zeroIdealSheaf_eq_zeroIdealSheaf_iff`). Together with
`InvertibleSheaf.exists_ne_zero_zeroIdealSheaf_eq_iff`, this identifies the effective Cartier
divisors in the class of `L` with the nonzero sections of `L` up to global units: the complete
linear system of `L`, as in Hartshorne, Proposition II.7.7. The zero scheme of a section is
unchanged by multiplication by a global unit (`InvertibleSheaf.zeroIdealSheaf_units_smul`) and by
transport along an isomorphism of line bundles (`InvertibleSheaf.zeroIdealSheaf_hom_app`).

More generally, if a map `φ : L₁ ⟶ L₂` of line bundles, twisted by the dual of `L₂` into the
structure sheaf, has an effective Cartier image ideal `I`, then `L₁ ⊗ L₂^∨ ≅ I` and
`L₂ ≅ L₁ ⊗ I^∨`.

## References

* The Stacks Project, Section 31.14, *Effective Cartier divisors and invertible sheaves*,
  especially Lemma 31.14.10 (Tag 01X0).
* R. Hartshorne, *Algebraic Geometry*, Proposition II.7.7.
* The comparison of sections with the same zero scheme and the construction of a section cutting
  out a given divisor follow `zeroDivisor_eq_iff_exists_smul` and `exists_zeroDivisor_eq` in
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

section Evaluation

/-- Global sections of `L` are functionals on its internal-Hom dual: a section `s` corresponds to
evaluation at `s`. -/
private def evaluationEquiv :
    Γ(L.obj, ⊤) ≃ ((ihom L.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) :=
  L.obj.unitHomEquivTop.symm.trans (Scheme.Modules.dualHomUnitEquiv L.obj).symm

/-- The zero ideal sheaf of a section is the image ideal of evaluation at the section. -/
private lemma imageIdealSheaf_evaluationEquiv (s : Γ(L.obj, ⊤)) :
    (L.evaluationEquiv s).imageIdealSheaf = L.zeroIdealSheaf s := by
  ext U : 2
  rw [zeroIdealSheaf_ideal]
  exact Scheme.Modules.Hom.imageIdealSheaf_ideal _ _

/-- Evaluation at `a • s` is evaluation at `s` followed by multiplication by `a`. -/
private lemma evaluationEquiv_smul (a : Γ(X, ⊤)) (s : Γ(L.obj, ⊤)) :
    L.evaluationEquiv (a • s) =
      L.evaluationEquiv s ≫ Scheme.Modules.globalSectionsSmul _ a := by
  let t := L.obj.unitHomEquivTop.symm s
  have h : L.obj.unitHomEquivTop.symm (a • s) = t ≫ L.obj.globalSectionsSmul a := by
    rw [Equiv.symm_apply_eq, Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply,
      Scheme.Modules.globalSectionsSmul_app_top_apply]
  -- The two sides are compared in `𝟙_ X.Modules ⟶ L.obj`, which `rw` does not identify with the
  -- type of morphisms out of `SheafOfModules.unit`.
  refine (congrArg (Scheme.Modules.dualHomUnitEquiv L.obj).symm h).trans
    ((Scheme.Modules.dualHomUnitEquiv L.obj).symm_apply_eq.mpr ?_)
  exact ((Scheme.Modules.dualHomUnitEquiv_comp_globalSectionsSmul L.obj _ a).trans
    (congrArg (· ≫ L.obj.globalSectionsSmul a)
      ((Scheme.Modules.dualHomUnitEquiv L.obj).apply_symm_apply t))).symm

/-- Multiplying a section by a global unit does not change its zero scheme. -/
@[simp]
theorem zeroIdealSheaf_units_smul (u : Γ(X, ⊤)ˣ) (s : Γ(L.obj, ⊤)) :
    L.zeroIdealSheaf ((u : Γ(X, ⊤)) • s) = L.zeroIdealSheaf s := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let e : D ≅ D :=
    { hom := Scheme.Modules.globalSectionsSmul D u
      inv := Scheme.Modules.globalSectionsSmul D ↑u⁻¹
      hom_inv_id := by
        rw [← Scheme.Modules.globalSectionsSmul_mul, Units.inv_mul,
          Scheme.Modules.globalSectionsSmul_one]
      inv_hom_id := by
        rw [← Scheme.Modules.globalSectionsSmul_mul, Units.mul_inv,
          Scheme.Modules.globalSectionsSmul_one] }
  rw [← imageIdealSheaf_evaluationEquiv, ← imageIdealSheaf_evaluationEquiv, evaluationEquiv_smul,
    ← Scheme.Modules.globalSectionsSmul_naturality]
  exact Scheme.Modules.Hom.imageIdealSheaf_comp_iso _ e

/-- Transporting a section along an isomorphism of line bundles does not change its zero
scheme. -/
@[simp]
theorem zeroIdealSheaf_hom_app {K : InvertibleSheaf X} (e : L.obj ≅ K.obj) (s : Γ(L.obj, ⊤)) :
    K.zeroIdealSheaf (e.hom.app ⊤ s) = L.zeroIdealSheaf s := by
  -- Precomposition with `e` identifies the duals of `K` and `L`.
  let d : (ihom K.obj).obj (𝟙_ X.Modules) ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    (MonoidalClosed.internalHom.mapIso e.op).app (𝟙_ X.Modules)
  have he :
      K.obj.unitHomEquivTop.symm (e.hom.app ⊤ s) = L.obj.unitHomEquivTop.symm s ≫ e.hom := by
    rw [Equiv.symm_apply_eq, Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
  have h : K.evaluationEquiv (e.hom.app ⊤ s) = d.hom ≫ L.evaluationEquiv s :=
    (congrArg (Scheme.Modules.dualHomUnitEquiv K.obj).symm he).trans
      (Scheme.Modules.dualHomUnitEquiv_symm_comp (L.obj.unitHomEquivTop.symm s) e.hom)
  rw [← imageIdealSheaf_evaluationEquiv, ← imageIdealSheaf_evaluationEquiv, h]
  exact Scheme.Modules.Hom.imageIdealSheaf_comp_iso _ d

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
  rw [← imageIdealSheaf_evaluationEquiv, Equiv.apply_symm_apply,
    Scheme.Modules.Hom.imageIdealSheaf_comp_iso, Scheme.IdealSheafData.sheafιUnit_def]
  -- The image ideal of the inclusion `I ⟶ 𝒪_X` is `I`: on affine opens both are the sections
  -- of `I`.
  ext U t
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal,
    ← Scheme.IdealSheafData.sections_eq_ideal, ← SetLike.mem_coe,
    ← Scheme.IdealSheafData.range_sheafι_app]
  exact Iff.rfl

end Evaluation

variable [IsIntegral X]

/-- On an integral scheme, evaluation at a nonzero section of a line bundle embeds the dual line
bundle in the structure sheaf. -/
private theorem mono_evaluationEquiv {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    Mono (L.evaluationEquiv s) := by
  have hφ₀ : L.evaluationEquiv s ≠ 0 := by
    intro hz
    apply hs
    calc
      s = L.evaluationEquiv.symm (L.evaluationEquiv s) :=
        (L.evaluationEquiv.symm_apply_apply s).symm
      _ = 0 := by
        rw [hz]
        exact (congrArg L.obj.unitHomEquivTop (Scheme.Modules.dualHomUnitEquiv_zero L.obj)).trans
          (Scheme.Modules.unitHomEquivTop_zero L.obj)
  -- `dual_obj` compares the bundled dual with the internal Hom used by evaluation.
  let e : (dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) := eqToIso (dual_obj L)
  have hφ : e.hom ≫ L.evaluationEquiv s ≠ 0 :=
    fun hz ↦ hφ₀ ((Limits.comp_eq_zero_iff_of_epi e.hom).mp hz)
  have := (dual L).mono_of_ne_zero_to_unit _ hφ
  simpa only [Iso.inv_hom_id_assoc] using mono_comp e.inv (e.hom ≫ L.evaluationEquiv s)

/-- On an integral scheme, evaluation at a nonzero section `s` embeds the dual line bundle in the
structure sheaf, with image the zero ideal sheaf of `s`. -/
private theorem exists_mono_imageIdealSheaf_eq_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    ∃ φ : (dual L).obj ⟶ 𝟙_ X.Modules, Mono φ ∧ φ.imageIdealSheaf = L.zeroIdealSheaf s := by
  have := L.mono_evaluationEquiv hs
  let e : (dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) := eqToIso (dual_obj L)
  exact ⟨e.hom ≫ L.evaluationEquiv s, mono_comp _ _,
    (Scheme.Modules.Hom.imageIdealSheaf_comp_iso _ e).trans (L.imageIdealSheaf_evaluationEquiv s)⟩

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

/-- On an integral scheme, two sections of a line bundle have the same zero scheme exactly when
they differ by a global unit. -/
theorem zeroIdealSheaf_eq_zeroIdealSheaf_iff {s t : Γ(L.obj, ⊤)} :
    L.zeroIdealSheaf s = L.zeroIdealSheaf t ↔ ∃ u : Γ(X, ⊤)ˣ, (u : Γ(X, ⊤)) • t = s := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ L.zeroIdealSheaf_units_smul u t⟩
  by_cases hs : s = 0
  · subst hs
    rw [(L.zeroIdealSheaf_eq_bot_iff 0).mpr rfl, eq_comm, zeroIdealSheaf_eq_bot_iff] at h
    exact ⟨1, by rw [h, smul_zero]⟩
  have ht : t ≠ 0 := by
    rintro rfl
    rw [(L.zeroIdealSheaf_eq_bot_iff 0).mpr rfl, zeroIdealSheaf_eq_bot_iff] at h
    exact hs h
  have := L.mono_evaluationEquiv hs
  have := L.mono_evaluationEquiv ht
  rw [← L.imageIdealSheaf_evaluationEquiv, ← L.imageIdealSheaf_evaluationEquiv,
    Scheme.Modules.Hom.imageIdealSheaf_eq_iff_exists_iso_comp_eq] at h
  obtain ⟨α, hα⟩ := h
  -- The automorphism `α` of the dual line bundle is multiplication by a global unit `u`.
  have : SheafOfModules.isInvertible X ((ihom L.obj).obj (𝟙_ X.Modules)) :=
    (SheafOfModules.isInvertible X).prop_of_iso (eqToIso (dual_obj L)) (dual L).property
  let u := (Scheme.Modules.unitsGlobalSectionsMulEquivAut _).symm (Aut.of α)
  refine ⟨u, L.evaluationEquiv.injective ?_⟩
  rw [L.evaluationEquiv_smul, ← Scheme.Modules.globalSectionsSmul_naturality,
    Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  exact hα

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
  rw [hs, (L.zeroIdealSheaf_eq_bot_iff 0).mpr rfl] at hI
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact hI.stalkIdeal_ne_bot x (Scheme.IdealSheafData.stalkIdeal_bot x)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
