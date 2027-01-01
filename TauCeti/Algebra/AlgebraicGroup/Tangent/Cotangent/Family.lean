/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.LinearAlgebra.Prod.Pi

/-!
# Restriction of the cotangent space to a family of groups

Let `π : T → G` and `x i : K i → G` be homomorphisms of affine monoid schemes over `R`, for a family
of indices `i`. We define the restriction map from the cotangent space of `G` at the identity to the
product of the cotangent spaces of `T` and of the `K i`. The main example is a split reductive group
`G` with a maximal torus `T` and its root subgroups `K i`.

We write `Lie G` for the dual of the cotangent space of `G` at the identity. For a finite family,
the images of `Lie T` and of the `Lie K i` in `Lie G` span the range of the dual of the restriction
map. So they span `Lie G` if the restriction map is bijective. The converse fails, as `Lie G` does
not see torsion in the cotangent space: for the group `μ_p` over `ℤ`, with `T` trivial and the
family empty, `Lie G` vanishes, but the cotangent space is `ℤ/p`.

## Main definitions

* `BialgHom.cotangentSpaceFamilyMap`: the restriction map.

## Main results

* `BialgHom.range_dualMap_cotangentSpaceFamilyMap`: for a finite family, the range of the
  dual of the restriction map is the sum of the images of `Lie T` and of the `Lie K i`.
* `BialgHom.cotangentSpaceFamilyMap_injective_of_range_sup_iSup_range_eq_top`: if these images
  span `Lie G` and the cotangent space of `G` is projective, then the restriction map is injective.
* `Derivation.range_dualCotangentMap_sup_iSup_range_eq_top_of_bijective`: for a finite family, these
  images span `Lie G` if the restriction map is bijective.
-/

public section

open TauCeti TauCeti.Bialgebra

variable {R H L ι : Type*} {K : ι → Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing L] [Bialgebra R L] [∀ i, CommRing (K i)] [∀ i, Bialgebra R (K i)]

namespace BialgHom

/-- Restriction of the cotangent space at the identity along the homomorphisms `π` and `x i`. -/
noncomputable def cotangentSpaceFamilyMap (π : H →ₐc[R] L) (x : ∀ i, H →ₐc[R] K i) :
    CotangentSpace R H →ₗ[R] CotangentSpace R L × (∀ i, CotangentSpace R (K i)) :=
  (cotangentSpaceMap π).prod (LinearMap.pi fun i ↦ cotangentSpaceMap (x i))

/-- Restriction along `π` and the `x i` is the linear map into the product whose components are the
maps that `π` and each `x i` induce on cotangent spaces at the identity. -/
theorem cotangentSpaceFamilyMap_def (π : H →ₐc[R] L) (x : ∀ i, H →ₐc[R] K i) :
    cotangentSpaceFamilyMap π x =
      (cotangentSpaceMap π).prod (LinearMap.pi fun i ↦ cotangentSpaceMap (x i)) :=
  (rfl)

/-- Restriction sends a cotangent vector `v` to the pair of its image under `π` and the family of
its images under the `x i`. -/
@[simp]
theorem cotangentSpaceFamilyMap_apply (π : H →ₐc[R] L) (x : ∀ i, H →ₐc[R] K i)
    (v : CotangentSpace R H) : cotangentSpaceFamilyMap π x v =
      (cotangentSpaceMap π v, fun i ↦ cotangentSpaceMap (x i) v) :=
  (rfl)

/-- For a finite family, the range of the dual of restriction from the cotangent space of `G` to the
product of those of `T` and of the `K i` is the sum of the images of `Lie T` and of the `Lie K i` in
`Lie G`. -/
theorem range_dualMap_cotangentSpaceFamilyMap [Finite ι] (π : H →ₐc[R] L)
    (x : ∀ i, H →ₐc[R] K i) :
    LinearMap.range (cotangentSpaceFamilyMap π x).dualMap =
      LinearMap.range (Derivation.dualCotangentMap π) ⊔
        ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) := by
  simp only [cotangentSpaceFamilyMap_def, Derivation.dualCotangentMap_eq_dualMap,
    LinearMap.range_dualMap_prod_pi]

/-- If the cotangent space of `G` at the identity is projective and `Lie G` is the sum of the images
of `Lie T` and of the `Lie K i`, then a cotangent vector of `G` is determined by its restrictions to
`T` and to the `K i`. The family can be infinite. -/
theorem cotangentSpaceFamilyMap_injective_of_range_sup_iSup_range_eq_top
    [Module.Projective R (CotangentSpace R H)] {π : H →ₐc[R] L} {x : ∀ i, H →ₐc[R] K i}
    (h : LinearMap.range (Derivation.dualCotangentMap π) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) = ⊤) :
    Function.Injective (cotangentSpaceFamilyMap π x) := by
  simp only [Derivation.dualCotangentMap_eq_dualMap] at h
  have hs := LinearMap.range_eq_top.mp <| top_le_iff.mp <| h.ge.trans <|
    LinearMap.range_dualMap_sup_iSup_le_range_dualMap_prod_pi _ _
  rw [← cotangentSpaceFamilyMap_def] at hs
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦
    (Module.forall_dual_apply_eq_zero_iff R v).mp fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := hs φ
  rw [LinearMap.dualMap_apply, hv, map_zero]

end BialgHom

/-- If restriction identifies the cotangent space of `G` with the product of those of `T` and of
finitely many `K i`, then `Lie G` is spanned by the images of `Lie T` and of the `Lie K i`. -/
theorem Derivation.range_dualCotangentMap_sup_iSup_range_eq_top_of_bijective [Finite ι]
    {π : H →ₐc[R] L} {x : ∀ i, H →ₐc[R] K i}
    (h : Function.Bijective (π.cotangentSpaceFamilyMap x)) :
    LinearMap.range (dualCotangentMap π) ⊔ ⨆ i, LinearMap.range (dualCotangentMap (x i)) = ⊤ := by
  rw [← BialgHom.range_dualMap_cotangentSpaceFamilyMap, LinearMap.range_eq_top]
  -- `LinearEquiv.dualMap` is `LinearMap.dualMap` of the underlying linear map, by definition.
  exact (LinearEquiv.ofBijective _ h).dualMap.surjective
