/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.StalkSurjective
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Pulling back sections along a closed immersion

Let `i : Z ⟶ X` be a closed immersion with ideal sheaf `I`. For every sheaf of modules `M` on `X`
the unit `M ⟶ i_* i^* M` is an epimorphism, given on the stalks at `x` by the quotient map
`M_x → M_x / I_x M_x`. If `M` is quasi-coherent, the same holds on sections over an affine open `U`
of `X`: pulling back sections `Γ(M, U) → Γ(i^* M, i⁻¹ U)` is surjective with kernel
`I(U) · Γ(M, U)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackSections_surjective_of_isClosedImmersion`: pulling back
  sections over an affine open along a closed immersion is surjective.
* `AlgebraicGeometry.Scheme.Hom.ker_pullbackSections_of_isClosedImmersion`: its kernel is
  `I(U) · Γ(M, U)`.
* `AlgebraicGeometry.Scheme.Hom.stalkₗ_unit_app_surjective_of_isClosedImmersion` and
  `AlgebraicGeometry.Scheme.Hom.ker_stalkₗ_unit_app_of_isClosedImmersion`: the stalk of
  `M ⟶ i_* i^* M` at `x` is surjective with kernel `I_x · M_x`.
* `AlgebraicGeometry.Scheme.Modules.epi_pullbackPushforwardAdjunction_unit_app`: the unit
  `M ⟶ i_* i^* M` is an epimorphism.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- For a closed immersion `i` and an affine open `U`, every section of `i^* M` over `i⁻¹ U` is
the pullback of a section of `M` over `U`, as `Γ(X, U) → Γ(Z, i⁻¹ U)` is surjective. -/
theorem pullbackSections_surjective_of_isClosedImmersion {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Surjective (i.pullbackSections M U) := by
  have hV := hU.preimage i
  let := (i.app U).hom.toAlgebra
  intro y
  obtain ⟨x, rfl⟩ := (i.pullbackSectionsEquiv M hU hV).surjective y
  obtain ⟨s, rfl⟩ :=
    TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U) (i.app_surjective U hU) x
  exact ⟨s, (i.pullbackSectionsEquiv_one_tmul M hU hV s).symm⟩

/-- Along a closed immersion `i` with ideal sheaf `I`, a section of a quasi-coherent `M` over an
affine open `U` pulls back to zero on `i⁻¹ U` exactly when it lies in `I(U) · Γ(M, U)`. -/
theorem ker_pullbackSections_of_isClosedImmersion {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) :
    LinearMap.ker (i.pullbackSections M U) = i.ker.ideal U • ⊤ := by
  have hU : IsAffineOpen U.val := U.property
  have hV := hU.preimage i
  let := (i.app U).hom.toAlgebra
  -- `x ↦ 1 ⊗ x` has kernel `I(U) · Γ(M, U)`: `Γ(X, U) → Γ(Z, i⁻¹ U)` is onto with kernel `I(U)`.
  have h := TensorProduct.ker_mk_one_of_surjective (M := Γ(M, U)) (i.app_surjective U hU)
  rw [RingHom.algebraMap_toAlgebra, ← i.ker_apply U] at h
  ext s
  rw [← h, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (i.pullbackSectionsEquiv M hU hV).symm.map_eq_zero_iff,
    i.pullbackSectionsEquiv_symm_pullbackSections, TensorProduct.mk_apply]
  -- Both sides are `1 ⊗ₜ s`; `Γ(X, U)` acts on `Γ(Z, i⁻¹ U)` via `RingHom.toAlgebra` on the left
  -- and via `Module.compHom` (the `ModuleCat.extendScalars` form of `pullbackSectionsEquiv`) on
  -- the right. Both are restriction of scalars along `i.app U`, so they agree by definition.
  exact Iff.rfl

section Stalk

open Scheme.Modules

variable {X Z : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules)

/-- The stalk at `i z` of the unit `M ⟶ i_* i^* M`, followed by `(i_* i^* M)_{i z} → (i^* M)_z`, is
the canonical map `M_{i z} → (i^* M)_z`. -/
private theorem stalkPushforwardₛₗ_stalkₗ_unit_app (z : Z) (m : M.presheaf.stalk (i z)) :
    stalkPushforwardₛₗ i ((pullback i).obj M) z
        (((pullbackPushforwardAdjunction i).unit.app M).stalkₗ (i z) m) =
      TauCeti.SheafOfModules.toPullbackStalk i.toRingCatSheafHom M z m := by
  obtain ⟨U, hz, s, rfl⟩ := M.presheaf.exists_germ_eq m
  refine (congrArg _ (Hom.stalkₗ_germ _ U (i z) hz s)).trans ?_
  refine (stalkPushforwardₛₗ_germ i _ z U hz _).trans ?_
  -- `X.Modules` is by definition the category of sheaves of modules over `X.ringCatSheaf`
  exact (TauCeti.SheafOfModules.toPullbackStalk_germ i.toRingCatSheafHom M z U hz s).symm

variable [IsClosedImmersion i]

private theorem ringStalkMap_surjective (z : Z) :
    Function.Surjective (TauCeti.SheafOfModules.ringStalkMap i.toRingCatSheafHom z) := by
  rw [i.ringStalkMap_toRingCatSheafHom]
  exact i.stalkMap_surjective z

/-- For a closed immersion `i` and any sheaf of modules `M`, the unit `M ⟶ i_* i^* M` is surjective
on stalks. -/
theorem stalkₗ_unit_app_surjective_of_isClosedImmersion (x : X) :
    Function.Surjective (((pullbackPushforwardAdjunction i).unit.app M).stalkₗ x) := by
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    intro t
    obtain ⟨m, hm⟩ := TauCeti.SheafOfModules.toPullbackStalk_surjective i.toRingCatSheafHom M z
      (i.ringStalkMap_surjective z) (stalkPushforwardₛₗ i ((pullback i).obj M) z t)
    exact ⟨m, (stalkPushforwardₛₗ_bijective i _ z i.isEmbedding.isInducing).1
      ((i.stalkPushforwardₛₗ_stalkₗ_unit_app M z m).trans hm)⟩
  · have := subsingleton_stalk_pushforward_of_notMem_closure_range i ((pullback i).obj M)
      (i.isClosedEmbedding.isClosed_range.closure_eq.symm ▸ hx)
    exact fun t ↦ ⟨0, Subsingleton.elim (α := ((pushforward i).obj _).presheaf.stalk x) _ _⟩

/-- For a closed immersion `i` with ideal sheaf `I` and any sheaf of modules `M`, the kernel of
`M ⟶ i_* i^* M` on the stalks at `x` is `I_x · M_x`. -/
theorem ker_stalkₗ_unit_app_of_isClosedImmersion (x : X) :
    LinearMap.ker (((pullbackPushforwardAdjunction i).unit.app M).stalkₗ x) =
      i.ker.stalkIdeal x • ⊤ := by
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    refine Submodule.ext fun m ↦ LinearMap.mem_ker.trans <|
      (map_eq_zero_iff _ (stalkPushforwardₛₗ_bijective i _ z i.isEmbedding.isInducing).1).symm.trans
        ((Eq.congr_left (i.stalkPushforwardₛₗ_stalkₗ_unit_app M z m)).trans ?_)
    have h := TauCeti.SheafOfModules.toPullbackStalk_eq_zero_iff i.toRingCatSheafHom M z
      (i.ringStalkMap_surjective z) m
    rwa [i.ringStalkMap_toRingCatSheafHom, i.ker_stalkMap_of_isClosedImmersion] at h
  · have := subsingleton_stalk_pushforward_of_notMem_closure_range i ((pullback i).obj M)
      (i.isClosedEmbedding.isClosed_range.closure_eq.symm ▸ hx)
    rw [i.stalkIdeal_ker_eq_top_of_notMem_range hx, Submodule.top_smul]
    exact eq_top_iff.2 fun m _ ↦
      Subsingleton.elim (α := ((pushforward i).obj _).presheaf.stalk x) _ _

end Stalk

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- For a closed immersion `i` and any sheaf of modules `M`, the unit `M ⟶ i_* i^* M` is an
epimorphism. -/
instance epi_pullbackPushforwardAdjunction_unit_app {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) : Epi ((pullbackPushforwardAdjunction i).unit.app M) :=
  Preadditive.epi_of_isZero_cokernel _ ((isZero_iff_forall_subsingleton_stalk _).2 fun x ↦
    Hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ _
      (i.stalkₗ_unit_app_surjective_of_isClosedImmersion M x))

end AlgebraicGeometry.Scheme.Modules
