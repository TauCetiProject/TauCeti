/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Pulling back sections along a closed immersion

Let `i : Z ⟶ X` be a closed immersion with ideal sheaf `I`, `M` a quasi-coherent sheaf on `X` and
`U` an affine open of `X`. Pulling back sections `Γ(M, U) → Γ(i^* M, i⁻¹ U)` is surjective with
kernel `I(U) · Γ(M, U)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackSections_surjective_of_isClosedImmersion`: pulling back
  sections over an affine open along a closed immersion is surjective.
* `AlgebraicGeometry.Scheme.Hom.ker_pullbackSections_of_isClosedImmersion`: its kernel is
  `I(U) · Γ(M, U)`.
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

end AlgebraicGeometry.Scheme.Hom
