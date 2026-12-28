/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.Algebra.Coalgebra.Comodule.OfInjective

/-!
# Stable homogeneous components of a comodule

Let `M` be a right comodule over a coalgebra `C`, with a decomposition `𝒜` of the underlying
module. If the coaction maps `𝒜 i` into the image of `𝒜 i ⊗ C` in `M ⊗ C`, then `𝒜 i` is a comodule
in its own right and its inclusion into `M` is a morphism of comodules. The decomposition splits
this inclusion, so `C` need not be flat.

The exterior and symmetric powers of a comodule are the examples for the gradings of the exterior
and of the symmetric algebra, see `TauCeti.Comodule.exteriorPower` and
`TauCeti.Comodule.symmetricPower`.

## Main declarations

* `TauCeti.Comodule.homogeneousComponent`: the comodule structure on a stable component `𝒜 i`, with
  coaction `TauCeti.Comodule.homogeneousComponentCoact`.
* `TauCeti.Comodule.Hom.homogeneousComponentSubtype`: the inclusion of `𝒜 i` as a morphism of
  comodules.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] [DecidableEq ι]
  (𝒜 : ι → Submodule R M) [DirectSum.Decomposition 𝒜] (i : ι)
  (h : ∀ x ∈ 𝒜 i, coact (R := R) (C := C) x ∈ DirectSum.decomposeTensor 𝒜 C i)

/-- The restriction of the coaction of `M` to a stable component `𝒜 i`. -/
noncomputable def homogeneousComponentCoact : 𝒜 i →ₗ[R] 𝒜 i ⊗[R] C :=
  LinearMap.codRestrictOfInjective (coact (R := R) (C := C) ∘ₗ (𝒜 i).subtype)
    ((𝒜 i).subtype.rTensor C) (DirectSum.subtype_rTensor_injective 𝒜 C i)
    (fun x ↦ DirectSum.decomposeTensor_apply (ℳ := 𝒜) (N := C) ▸ h x x.property)

/-- Including the coaction of a stable component recovers the coaction of `M`. -/
@[simp]
theorem subtype_rTensor_homogeneousComponentCoact (x : 𝒜 i) :
    (𝒜 i).subtype.rTensor C (homogeneousComponentCoact 𝒜 i h x) =
      coact (R := R) (C := C) (x : M) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- A stable component of a comodule, as a comodule. This is not an instance, since the stability
`h` is data to be given. No flatness hypothesis on `C` is needed. -/
@[implicit_reducible]
noncomputable def homogeneousComponent : Comodule R C (𝒜 i) :=
  ofInjective (homogeneousComponentCoact 𝒜 i h) (𝒜 i).subtype Subtype.val_injective
    (DirectSum.subtype_rTensor_injective 𝒜 (C ⊗[R] C) i)
    (LinearMap.ext (subtype_rTensor_homogeneousComponentCoact 𝒜 i h))

/-- The coaction of a stable component is the restricted coaction. -/
@[simp]
theorem homogeneousComponent_coact :
    letI := homogeneousComponent 𝒜 i h
    coact (R := R) (C := C) (M := 𝒜 i) = homogeneousComponentCoact 𝒜 i h :=
  ofInjective_coact ..

/-- The inclusion of a stable component, as a morphism of comodules. -/
noncomputable def Hom.homogeneousComponentSubtype :
    letI := homogeneousComponent 𝒜 i h
    Hom R C (𝒜 i) M :=
  letI := homogeneousComponent 𝒜 i h
  { toLinearMap := (𝒜 i).subtype
    map_coact := by
      rw [homogeneousComponent_coact]
      exact LinearMap.ext (subtype_rTensor_homogeneousComponentCoact 𝒜 i h) }

@[simp]
theorem Hom.homogeneousComponentSubtype_toLinearMap :
    letI := homogeneousComponent 𝒜 i h
    (homogeneousComponentSubtype 𝒜 i h).toLinearMap = (𝒜 i).subtype :=
  (rfl)

@[simp]
theorem Hom.homogeneousComponentSubtype_apply (x : 𝒜 i) :
    letI := homogeneousComponent 𝒜 i h
    homogeneousComponentSubtype 𝒜 i h x = (x : M) :=
  (rfl)

end TauCeti.Comodule
