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
# Sections under flat base change

Let `X` be a scheme over a commutative ring `R`, let `R → S` be a ring map and let `Y = X ×_R S`
be the base change, given as a cartesian square with projection `g : Y ⟶ X`. For a quasi-coherent
sheaf `M` on `X` and a quasi-compact quasi-separated open `U` of `X`, flat base change of sections
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated`) identifies the
sections of `g^* M` over `g⁻¹ U` with `S ⊗[R] Γ(U, M)`, through pullback of sections. This file
records consequences used to compare sections, for instance global sections of a
quasi-compact quasi-separated scheme, before and after base change:

* when `R → S` is flat, the pullbacks of the sections of `M` over `U` span the sections of
  `g^* M` over `g⁻¹ U` both over `S` and over the functions on `g⁻¹ U`;
* when `R → S` is faithfully flat, for instance a field extension, pulling back sections over `U`
  is injective;
* flat base change preserves linear independence of sections over `U`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.span_range_pullbackSections_of_isPullback`;
* `AlgebraicGeometry.Scheme.Hom.span_range_pullbackSections_over_functions_of_isPullback`;
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isPullback`;
* `AlgebraicGeometry.Scheme.Hom.linearIndependent_pullbackSections_of_isQuasiSeparated`;
* `AlgebraicGeometry.Scheme.Hom.linearIndependent_pullbackSections_of_isPullback`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

include H in
/-- Flat base change of sections over a quasi-compact quasi-separated open `U`, for a given action
of `S` on the sections of `g^* M` over `g⁻¹ U`: the pullbacks of the sections of `M` over `U` span
the sections of `g^* M` over `g⁻¹ U`, and pulling back is injective when `R → S` is faithfully
flat. -/
private lemma span_range_pullbackSections_and_injective [Module.Flat R S] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      Submodule.span S (Set.range (g.pullbackSections M U)) = ⊤ ∧
        (Module.FaithfullyFlat R S → Function.Injective (g.pullbackSections M U)) := by
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  intro _ _
  -- `R` acts on sections over `U` through the functions on `U`, and on sections of `g^* M`
  -- through `R → S`.
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Module R Γ(M, U) := Module.compHom _ (algebraMap R Γ(X, U))
  let : Module R Γ((pullback g).obj M, g ⁻¹ᵁ U) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R Γ(X, U) Γ(M, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hφ := g.isBaseChange_pullbackSections_of_isQuasiSeparated M H hU hU'
  rw [← funext (g.pullbackSectionsBaseLinear_apply M U H.toCommSq)]
  exact ⟨hφ.span_range_eq_top, fun _ ↦
    (LinearMap.injective_iff_tensorProduct_mk_injective hφ.liftBaseChange_injective).mpr
      (Module.FaithfullyFlat.tensorProduct_mk_injective Γ(M, U))⟩

include H in
/-- **Pulled-back sections span after flat base change.** For a flat ring map `R → S`, a
quasi-coherent sheaf `M` on a scheme `X` over `R`, the base change `g : Y = X ×_R S ⟶ X` and a
quasi-compact quasi-separated open `U` of `X`, the pullbacks of the sections of `M` over `U` span
the sections of `g^* M` over `g⁻¹ U` over `S`. The action of `S` is any one compatible with the
action of the functions on `g⁻¹ U`, such as the usual action on global sections when `U = ⊤`. -/
theorem span_range_pullbackSections_of_isPullback [Module.Flat R S] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      Submodule.span S (Set.range (g.pullbackSections M U)) = ⊤ := by
  intro _ _
  exact (span_range_pullbackSections_and_injective g M H hU hU').1

include H in
/-- Under flat base change, pullbacks of sections over a quasi-compact quasi-separated open
span the sections on its preimage over the ring of functions on that preimage. -/
theorem span_range_pullbackSections_over_functions_of_isPullback [Module.Flat R S]
    {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    Submodule.span Γ(Y, g ⁻¹ᵁ U) (Set.range (g.pullbackSections M U)) = ⊤ := by
  let := sectionsBaseModule S ((pullback g).obj M) (g ⁻¹ᵁ U)
  have := isScalarTower_sectionsBaseModule S ((pullback g).obj M) (g ⁻¹ᵁ U)
  apply span_eq_top_of_sectionsBaseModule S ((pullback g).obj M)
  exact g.span_range_pullbackSections_of_isPullback M H hU hU'

include H in
/-- **Pulling back sections is injective after faithfully flat base change.** For a faithfully
flat ring map `R → S`, for instance a field extension, a quasi-coherent sheaf `M` on a scheme `X`
over `R`, the base change `g : Y = X ×_R S ⟶ X` and a quasi-compact quasi-separated open `U` of
`X`, pulling back sections of `M` over `U` along `g` is injective. -/
theorem pullbackSections_injective_of_isPullback [Module.FaithfullyFlat R S] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    Function.Injective (g.pullbackSections M U) := by
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  let : Module S Γ((pullback g).obj M, g ⁻¹ᵁ U) :=
    Module.compHom _ (algebraMap S Γ(Y, g ⁻¹ᵁ U))
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  exact (span_range_pullbackSections_and_injective g M H hU hU').2 inferInstance

include H in
/-- A linearly independent family of sections over a quasi-compact quasi-separated open remains
linearly independent after flat base change. The actions of `R` and `S` are any ones compatible with
the actions of the functions. -/
theorem linearIndependent_pullbackSections_of_isQuasiSeparated [Module.Flat R S] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [IsScalarTower R Γ(X, U) Γ(M, U)]
      [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      {ι : Type*} {s : ι → Γ(M, U)}, LinearIndependent R s →
        LinearIndependent S (g.pullbackSections M U ∘ s) := by
  intro _ _ _ _ _ s hs
  let : Module R Γ((pullback g).obj M, g ⁻¹ᵁ U) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hc := g.isBaseChange_pullbackSections_of_isQuasiSeparated M H hU hU'
  have hi := Module.Flat.linearIndependent_one_tmul (S := S) hs
  have hm := hi.map' hc.equiv.toLinearMap (LinearMap.ker_eq_bot.mpr hc.equiv.injective)
  -- The base-change equivalence sends each tensor `1 ⊗ s i` to the pullback of `s i`.
  change LinearIndependent S (fun i ↦ hc.equiv ((1 : S) ⊗ₜ[R] s i)) at hm
  simp only [IsBaseChange.equiv_tmul, one_smul, pullbackSectionsBaseLinear_apply] at hm
  exact hm

include H in
/-- A linearly independent family of global sections remains linearly independent after flat
base change. The conclusion uses the base-ring action on global sections. -/
theorem linearIndependent_pullbackSections_of_isPullback [Module.Flat R S]
    [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type*} {s : ι → Γ(M, ⊤)}
    (hs : LinearIndependent R s) :
    LinearIndependent S (fun i ↦ g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge (s i)) := by
  let N := (pullback g).obj M
  let V := g ⁻¹ᵁ (⊤ : X.Opens)
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra S Γ(Y, V) := ((Y.baseRingToStructurePresheaf S).app (op V)).hom.toAlgebra
  -- The inverse image of `⊤` is `⊤`; use the standard global sections action there.
  let : Module S Γ(N, V) := globalSectionsBaseModule S Y N
  have : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun r m ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r m).symm
  have : IsScalarTower S Γ(Y, V) Γ(N, V) := .of_algebraMap_smul fun r m ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S Y N r m).symm
  simp only [pullbackSectionsLE_top]
  exact g.linearIndependent_pullbackSections_of_isQuasiSeparated M H (U := ⊤) isCompact_univ
    isQuasiSeparated_univ hs

end AlgebraicGeometry.Scheme.Hom

end
