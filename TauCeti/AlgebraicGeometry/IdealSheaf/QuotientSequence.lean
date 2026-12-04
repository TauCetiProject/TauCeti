/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Restricting an ideal module to a closed subscheme

For ideal sheaves `I` and `J` on a scheme `X`, with `i : V(I) ⟶ X`, there is a short exact
sequence `0 ⟶ IJ ⟶ J ⟶ i_* i^* J ⟶ 0`. In particular a section of `J` vanishes on restriction
to `V(I)` exactly when its underlying function is a section of `IJ`. Vanishing of `H¹(X, IJ)`
allows sections of the restriction to lift. These results apply to the consecutive layers of the
powers of a Cartier ideal.

The restriction and lifting statements are adapted from
[QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Tensor/Restriction.lean)
(Apache-2.0). The proof works for arbitrary ideal sheaves by computing the kernel and surjectivity
on affine opens.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

private lemma pullbackSections_sheaf_eq_zero_iff_of_isAffineOpen (U : X.affineOpens)
    (s : Γ(J.sheaf, U.val)) :
    I.subschemeι.pullbackSections J.sheaf U.val s = 0 ↔
      J.sheafι.app U.val s ∈ (I * J).sections U.val := by
  let i := I.subschemeι
  let R := Γ(X, U.val)
  let S := Γ(I.subscheme, i ⁻¹ᵁ U.val)
  let : Algebra R S := (i.app U.val).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap R S) := i.app_surjective U.val U.property
  let e := i.pullbackSectionsEquiv J.sheaf U.property (U.property.preimage i)
  let f : Γ(J.sheaf, U.val) →ₗ[R] R :=
    (J.sections U.val).subtype ∘ₗ (J.sheafSectionsEquiv U.val).toLinearMap
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (J.sheafSectionsEquiv U.val).injective
  have hker : RingHom.ker (algebraMap R S) = I.ideal U := by
    rw [RingHom.algebraMap_toAlgebra, ← i.ker_apply U, I.ker_subschemeι]
  have hrange : LinearMap.range f = J.ideal U := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype,
      J.sections_eq_ideal U]
  let q := TensorProduct.mk R S Γ(J.sheaf, U.val) 1
  have hp : e (q s) = i.pullbackSections J.sheaf U.val s :=
    i.pullbackSectionsEquiv_one_tmul J.sheaf U.property (U.property.preimage i) s
  have hq : q s = 0 ↔ s ∈ LinearMap.ker q := LinearMap.mem_ker.symm
  refine ((congrArg (· = 0) hp.symm).to_iff.trans (map_eq_zero_iff e e.injective)).trans
    (hq.trans ?_)
  -- Transport the affine tensor-product kernel through the inclusion into the ring of functions.
  have hf_app : f s = J.sheafι.app U.val s := J.coe_sheafSectionsEquiv_apply U.val s
  have hqker : LinearMap.ker q = I.ideal U • ⊤ :=
    (TensorProduct.ker_mk_one_of_surjective hsurj).trans (congrArg (· • ⊤) hker)
  rw [← hf_app, hqker]
  calc
    _ ↔ f s ∈ (I.ideal U • (⊤ : Submodule R Γ(J.sheaf, U.val))).map f := by
      rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective hf]
    _ ↔ _ := by
      rw [Submodule.map_smul'', Submodule.map_top, hrange,
        (I * J).sections_eq_ideal U, ideal_mul, Pi.mul_apply, Ideal.smul_eq_mul]
      exact Iff.rfl

private def mulSheafInclusion : (I * J).sheaf ⟶ J.sheaf :=
  J.sheafLift (I * J).sheafι fun U s ↦
    sections_mono (mul_le_of_le_one_left bot_le le_top) U ((I * J).sheafι_app_mem U s)

@[simp, reassoc]
private lemma mulSheafInclusion_sheafι : I.mulSheafInclusion J ≫ J.sheafι = (I * J).sheafι :=
  sheafLift_ι _ _ _

private lemma mulSheafInclusion_comp_unit :
    I.mulSheafInclusion J ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app J.sheaf = 0 := by
  -- The morphisms agree over every affine open, which detects equality of sheaf sections.
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply Scheme.Modules.sections_ext_of_isAffineOpen
  intro V hV hVU
  rw [← Scheme.Modules.Hom.naturality_apply]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  simp only [Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply, map_zero]
  rw [← Scheme.Hom.pullbackSections_apply]
  apply (I.pullbackSections_sheaf_eq_zero_iff_of_isAffineOpen J ⟨V, hV⟩ _).2
  let t := (I * J).sheaf.presheaf.map (homOfLE hVU).op s
  have he := ConcreteCategory.congr_hom
    (congrArg (Scheme.Modules.Hom.app · V) (I.mulSheafInclusion_sheafι J)) t
  exact he.symm ▸ (I * J).sheafι_app_mem V t

private lemma mem_range_mulSheafInclusion_app_iff (U : X.Opens) (s : Γ(J.sheaf, U)) :
    s ∈ Set.range ((I.mulSheafInclusion J).app U) ↔
      J.sheafι.app U s ∈ (I * J).sections U := by
  constructor
  · rintro ⟨t, rfl⟩
    have h := ConcreteCategory.congr_hom
      (congrArg (Scheme.Modules.Hom.app · U) (I.mulSheafInclusion_sheafι J)) t
    exact h.symm ▸ (I * J).sheafι_app_mem U t
  · intro hs
    let t := (I * J).sectionMk (J.sheafι.app U s) hs
    refine ⟨t, J.sheafι_app_injective U ?_⟩
    exact (ConcreteCategory.congr_hom
      (congrArg (Scheme.Modules.Hom.app · U) (I.mulSheafInclusion_sheafι J)) t).trans
      ((I * J).sheafι_app_sectionMk _ _)

/-- The restriction sequence `IJ ⟶ J ⟶ i_* i^* J` for `i : V(I) ⟶ X`. -/
def restrictionSequence : ShortComplex X.Modules :=
  ShortComplex.mk (I.mulSheafInclusion J) ((pullbackPushforwardAdjunction I.subschemeι).unit.app _)
    (I.mulSheafInclusion_comp_unit J)

/-- The first term of the restriction sequence is the product ideal module. -/
@[simp] theorem restrictionSequence_X₁ : (I.restrictionSequence J).X₁ = (I * J).sheaf := (rfl)

/-- The middle term of the restriction sequence is the original ideal module. -/
@[simp] theorem restrictionSequence_X₂ : (I.restrictionSequence J).X₂ = J.sheaf := (rfl)

/-- The last term of the restriction sequence is the direct image of the restricted ideal module. -/
@[simp] theorem restrictionSequence_X₃ :
    (I.restrictionSequence J).X₃ =
      (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj J.sheaf) := (rfl)

/-- The first arrow in the restriction sequence preserves inclusion into the structure sheaf. -/
@[reassoc]
theorem restrictionSequence_f_sheafι :
    (I.restrictionSequence J).f ≫ eqToHom (I.restrictionSequence_X₂ J) ≫ J.sheafι =
      eqToHom (I.restrictionSequence_X₁ J) ≫ (I * J).sheafι := by
  -- Expanding the component equalities gives identities in the category of scheme modules.
  change I.mulSheafInclusion J ≫ eqToHom rfl ≫ (J.sheafι : J.sheaf ⟶ Scheme.Modules.unit X) =
    eqToHom rfl ≫ ((I * J).sheafι : (I * J).sheaf ⟶ Scheme.Modules.unit X)
  simp only [eqToHom_refl]
  -- The identity laws see the two definitionally equal presentations of the module unit.
  erw [Category.id_comp, Category.id_comp]
  exact I.mulSheafInclusion_sheafι J

/-- The second arrow in the restriction sequence is the pullback–pushforward adjunction unit. -/
theorem restrictionSequence_g :
    (I.restrictionSequence J).g ≫ eqToHom (I.restrictionSequence_X₃ J) =
      eqToHom (I.restrictionSequence_X₂ J) ≫
        (pullbackPushforwardAdjunction I.subschemeι).unit.app J.sheaf := by
  -- Both identifications transport along the defining object equalities.
  change (pullbackPushforwardAdjunction I.subschemeι).unit.app J.sheaf ≫ eqToHom rfl =
    eqToHom rfl ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app J.sheaf
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The restriction sequence of the ideal module `J` on `V(I)` is short exact. -/
theorem shortExact_restrictionSequence : (I.restrictionSequence J).ShortExact := by
  refine {
    exact := (I.restrictionSequence J).exact_of_isBasis_sectionsFunctor X.isBasis_affineOpens ?_
    mono_f := ?_
    epi_g := ?_ }
  · intro U hU
    rw [ShortComplex.moduleCat_exact_iff]
    intro s hs
    have hz : I.subschemeι.pullbackSections J.sheaf U s = 0 :=
      (I.subschemeι.pullbackSections_apply J.sheaf U s).trans hs
    exact (I.mem_range_mulSheafInclusion_app_iff J U s).mpr
      ((I.pullbackSections_sheaf_eq_zero_iff_of_isAffineOpen J ⟨U, hU⟩ s).mp hz)
  · unfold restrictionSequence
    exact mono_of_mono_fac (I.mulSheafInclusion_sheafι J)
  · unfold restrictionSequence
    apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    intro U hU
    let i := I.subschemeι
    let : Algebra Γ(X, U) Γ(I.subscheme, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
    have hs : Function.Surjective (algebraMap Γ(X, U) Γ(I.subscheme, i ⁻¹ᵁ U)) :=
      i.app_surjective U hU
    intro y
    obtain ⟨s, hs⟩ := (i.pullbackSectionsEquiv J.sheaf hU (hU.preimage i)).surjective.comp
      (TensorProduct.mk_surjective Γ(X, U) Γ(J.sheaf, U) Γ(I.subscheme, i ⁻¹ᵁ U) hs) y
    exact ⟨s, (i.pullbackSections_apply J.sheaf U s).symm.trans
      ((i.pullbackSectionsEquiv_one_tmul J.sheaf hU (hU.preimage i) s).symm.trans hs)⟩

/-- A global section of `J` restricts to zero on `V(I)` exactly when its underlying function is a
section of the product ideal sheaf `IJ`. -/
theorem pullbackSections_sheaf_eq_zero_iff (s : Γ(J.sheaf, ⊤)) :
    I.subschemeι.pullbackSections J.sheaf ⊤ s = 0 ↔
      J.sheafι.app ⊤ s ∈ (I * J).sections ⊤ := by
  exact ((congrArg (· = 0) (I.subschemeι.pullbackSections_apply J.sheaf ⊤ s)).to_iff.trans
    (exact_sections (I.shortExact_restrictionSequence J) s)).trans
    (I.mem_range_mulSheafInclusion_app_iff J ⊤ s)

/-- Sections of the restriction of `J` to `V(I)` lift to global sections of `J` when the product
ideal sheaf `IJ` has vanishing first cohomology. -/
theorem surjective_pullbackSections_sheaf_of_subsingleton_cohomology_one
    (h : Subsingleton (Cohomology (I * J).sheaf 1)) :
    Function.Surjective (I.subschemeι.pullbackSections J.sheaf ⊤) := by
  intro y
  obtain ⟨s, hs⟩ := sections_surjective (I.shortExact_restrictionSequence J) h y
  exact ⟨s, (I.subschemeι.pullbackSections_apply J.sheaf ⊤ s).trans hs⟩

end AlgebraicGeometry.Scheme.IdealSheafData
