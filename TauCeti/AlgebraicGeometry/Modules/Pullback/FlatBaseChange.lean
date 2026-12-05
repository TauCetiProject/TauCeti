/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Global sections under flat base change

Let `X` be a quasi-compact quasi-separated scheme over a commutative ring `R`, let `R → S` be a
ring map and let `Y = X ×_R S` be the base change, given as a cartesian square with projection
`g : Y ⟶ X`. For a quasi-coherent sheaf `M` on `X`, flat base change of sections
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated`) identifies the
global sections of `g^* M` with `S ⊗[R] Γ(X, M)`, through pullback of sections. This file records
the two consequences used to compare global sections before and after base change:

* when `R → S` is flat, the pullbacks of the global sections of `M` span the global sections of
  `g^* M` over `S`;
* when `R → S` is faithfully flat, for instance a field extension, pulling back global sections is
  injective.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.span_range_pullbackSections_top_of_isPullback`;
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_top_injective_of_isPullback`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

include H in
/-- Flat base change of global sections, for the actions of the base rings on global sections:
pulling back global sections is a base change from `R` to `S`. -/
private lemma isBaseChange_pullbackSections_top [Module.Flat R S] [CompactSpace X]
    [QuasiSeparatedSpace X] :
    letI : Module R Γ((pullback g).obj M, ⊤) := Module.compHom _ (algebraMap R S)
    haveI : IsScalarTower R S Γ((pullback g).obj M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
    ∃ φ : Γ(M, ⊤) →ₗ[R] Γ((pullback g).obj M, ⊤), IsBaseChange S φ ∧
      ∀ s, φ s = g.pullbackSections M ⊤ s := by
  let : Module R Γ((pullback g).obj M, ⊤) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ((pullback g).obj M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  -- Pullback lands in sections over `g ⁻¹ᵁ ⊤`, which is `⊤` by definition.
  let : Module S Γ((pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    inferInstanceAs (Module S Γ((pullback g).obj M, ⊤))
  let : Module R Γ((pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    inferInstanceAs (Module R Γ((pullback g).obj M, ⊤))
  have : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun r s ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ((pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S Y _ r s).symm
  have : IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact ⟨g.pullbackSectionsBaseLinear M ⊤ H.toCommSq,
    g.isBaseChange_pullbackSections_of_isQuasiSeparated M H (U := ⊤) isCompact_univ
      isQuasiSeparated_univ,
    g.pullbackSectionsBaseLinear_apply M ⊤ H.toCommSq⟩

include H in
/-- **Pulled-back global sections span after flat base change.** For a flat ring map `R → S`, a
quasi-coherent sheaf `M` on a quasi-compact quasi-separated scheme `X` over `R` and the base change
`g : Y = X ×_R S ⟶ X`, the pullbacks of the global sections of `M` span the global sections of
`g^* M` over `S`. -/
theorem span_range_pullbackSections_top_of_isPullback [Module.Flat R S] [CompactSpace X]
    [QuasiSeparatedSpace X] :
    Submodule.span S
      (@Set.range Γ((pullback g).obj M, ⊤) _ (g.pullbackSections M ⊤)) = ⊤ := by
  let : Module R Γ((pullback g).obj M, ⊤) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ((pullback g).obj M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨φ, hφ, hφs⟩ := isBaseChange_pullbackSections_top g M H
  refine eq_top_iff.2 fun y _ ↦ hφ.inductionOn y (fun s ↦ Submodule.subset_span ⟨s, (hφs s).symm⟩)
    (fun c _ hn ↦ Submodule.smul_mem _ c hn) fun _ _ ↦ Submodule.add_mem _

include H in
/-- **Pulling back global sections is injective after faithfully flat base change.** For a
faithfully flat ring map `R → S`, for instance a field extension, a quasi-coherent sheaf `M` on a
quasi-compact quasi-separated scheme `X` over `R` and the base change `g : Y = X ×_R S ⟶ X`,
pulling back global sections of `M` along `g` is injective. -/
theorem pullbackSections_top_injective_of_isPullback [Module.FaithfullyFlat R S] [CompactSpace X]
    [QuasiSeparatedSpace X] : Function.Injective (g.pullbackSections M ⊤) := by
  let : Module R Γ((pullback g).obj M, ⊤) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ((pullback g).obj M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨φ, hφ, hφs⟩ := isBaseChange_pullbackSections_top g M H
  intro s t hst
  exact IsBaseChange.injective_of_tensorProduct_mk_injective hφ
    (Module.FaithfullyFlat.tensorProduct_mk_injective Γ(M, ⊤))
    ((hφs s).trans (hst.trans (hφs t).symm))

end AlgebraicGeometry.Scheme.Hom

end
