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
  let R := Γ(X, U.val)
  let f : Γ(J.sheaf, U.val) →ₗ[R] R :=
    (J.sections U.val).subtype ∘ₗ (J.sheafSectionsEquiv U.val).toLinearMap
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (J.sheafSectionsEquiv U.val).injective
  have hrange : LinearMap.range f = J.ideal U := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype,
      J.sections_eq_ideal U]
  have hf_app : f s = J.sheafι.app U.val s := J.coe_sheafSectionsEquiv_apply U.val s
  -- The kernel of pulling back sections is `I(U) · Γ(J, U)`; transport it through the inclusion
  -- into the ring of functions.
  rw [← LinearMap.mem_ker, I.subschemeι.ker_pullbackSections_of_isClosedImmersion J.sheaf U,
    I.ker_subschemeι, ← hf_app]
  calc
    _ ↔ f s ∈ (I.ideal U • (⊤ : Submodule R Γ(J.sheaf, U.val))).map f := by
      rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective hf]
    _ ↔ _ := by
      have hprod : (I * J).sections U.val = I.ideal U * J.ideal U :=
        ((I * J).sections_eq_ideal U).trans (congrFun (ideal_mul (I := I) (J := J)) U)
      rw [Submodule.map_smul'', Submodule.map_top, hrange, Ideal.smul_eq_mul, hprod]
      -- Both sides now say `f s ∈ I.ideal U * J.ideal U`. They differ only in the carrier of the
      -- membership, `Γ(X, U)` on the left and the unit-module sections
      -- `Γ(SheafOfModules.unit X.ringCatSheaf, U)` on the right, which unfold to the same ring.
      exact Iff.rfl

private lemma sheafHomOfLE_mul_comp_unit :
    (I * J).sheafHomOfLE (mul_le_of_le_one_left bot_le le_top) ≫
      (pullbackPushforwardAdjunction I.subschemeι).unit.app J.sheaf = 0 := by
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
  rw [sheafι_app_sheafHomOfLE_app]
  exact (I * J).sheafι_app_mem V _

/-- The restriction sequence `IJ ⟶ J ⟶ i_* i^* J` for `i : V(I) ⟶ X`. -/
@[expose, simps] def restrictionSequence : ShortComplex X.Modules :=
  ShortComplex.mk ((I * J).sheafHomOfLE (mul_le_of_le_one_left bot_le le_top))
    ((pullbackPushforwardAdjunction I.subschemeι).unit.app J.sheaf)
    (by exact I.sheafHomOfLE_mul_comp_unit J)

/-- The first arrow in the restriction sequence preserves inclusion into the structure sheaf. -/
@[reassoc]
theorem restrictionSequence_f_sheafι :
    (I.restrictionSequence J).f ≫ J.sheafι = (I * J).sheafι :=
  (I * J).sheafHomOfLE_sheafι _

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
    exact ((I * J).mem_range_sheafHomOfLE_app_iff _ U s).mpr
      ((I.pullbackSections_sheaf_eq_zero_iff_of_isAffineOpen J ⟨U, hU⟩ s).mp hz)
  · -- The first map is definitionally the inclusion `IJ ⟶ J`. Use that form for instance search.
    exact inferInstanceAs
      (Mono ((I * J).sheafHomOfLE (J := J) (mul_le_of_le_one_left bot_le le_top)))
  · rw [restrictionSequence_g]
    apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    intro U hU y
    obtain ⟨s, rfl⟩ := I.subschemeι.pullbackSections_surjective_of_isClosedImmersion J.sheaf hU y
    exact ⟨s, (I.subschemeι.pullbackSections_apply J.sheaf U s).symm⟩

/-- A section of `J` over `U` restricts to zero on the part of `V(I)` over `U` exactly when
its underlying function is a section of the product ideal sheaf `IJ` over `U`. -/
theorem pullbackSections_sheaf_eq_zero_iff {U : X.Opens} (s : Γ(J.sheaf, U)) :
    I.subschemeι.pullbackSections J.sheaf U s = 0 ↔
      J.sheafι.app U s ∈ (I * J).sections U := by
  have h := I.shortExact_restrictionSequence J
  have hU := h.exact.map_of_mono_of_preservesKernel (sectionsFunctor U) h.mono_f inferInstance
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hU
  rw [I.subschemeι.pullbackSections_apply J.sheaf U s]
  exact (hex s).trans ((I * J).mem_range_sheafHomOfLE_app_iff _ U s)

/-- Sections of the restriction of `J` to `V(I)` lift to global sections of `J` when the product
ideal sheaf `IJ` has vanishing first cohomology. -/
theorem surjective_pullbackSections_sheaf_of_subsingleton_cohomology_one
    (h : Subsingleton (Cohomology (I * J).sheaf 1)) :
    Function.Surjective (I.subschemeι.pullbackSections J.sheaf ⊤) := by
  intro y
  obtain ⟨s, hs⟩ := sections_surjective (I.shortExact_restrictionSequence J) h y
  exact ⟨s, (I.subschemeι.pullbackSections_apply J.sheaf ⊤ s).trans hs⟩

end AlgebraicGeometry.Scheme.IdealSheafData
