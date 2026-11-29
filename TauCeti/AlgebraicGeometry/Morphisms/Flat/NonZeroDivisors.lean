/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.Algebra.Regular.SMul

/-!
# Nonzerodivisors of the structure sheaf and flat morphisms

A flat ring map sends nonzerodivisors to nonzerodivisors, so along a flat morphism of schemes
`f : X ⟶ Y` the image under `f.appLE` of a nonzerodivisor on an affine open of `Y` is a
nonzerodivisor on every open of `X` above it, affine or not (`Scheme.Hom.isSMulRegular_appLE`),
using the fact that a section that is a nonzerodivisor on every affine open inside `U` is one on
every open subset of `U` (`Scheme.isSMulRegular_map_of_forall_affineOpens`). Since the identity is
flat, a nonzerodivisor on an affine open `U` therefore remains a nonzerodivisor on every open
subset of `U` (`IsAffineOpen.isSMulRegular_map`). Likewise, the pullback of a
nonzerodivisor along a flat morphism to an affine scheme is a nonzerodivisor on every affine open
of the source (`Scheme.Hom.isSMulRegular_map_appTop`); a nonzerodivisor of a ring `R` is one on
`Spec R` by `Scheme.isSMulRegular_ΓSpecIso_inv`. Consequently the global sections of a scheme
flat over `Spec R` form a torsion-free `R`-module (`Scheme.Hom.isTorsionFree_appTop`).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

variable {X : Scheme.{u}}

/-- A section over `U` whose restriction to every affine open inside `U` is a nonzerodivisor
restricts to a nonzerodivisor on every open subset `V ⊆ U`, affine or not. -/
theorem _root_.AlgebraicGeometry.Scheme.isSMulRegular_map_of_forall_affineOpens {U V : X.Opens}
    (hVU : V ≤ U) {a : Γ(X, U)} (ha : ∀ (W : X.affineOpens) (hWU : W.val ≤ U),
      IsSMulRegular Γ(X, W) (X.presheaf.map (homOfLE hWU).op a)) :
    IsSMulRegular Γ(X, V) (X.presheaf.map (homOfLE hVU).op a) := by
  intro t₁ t₂ h
  refine X.IsSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  replace hWV : W ≤ V := hWV
  refine ⟨W, hWV, hxW, ha ⟨W, hW⟩ (hWV.trans hVU) ?_⟩
  have hres := congrArg (X.presheaf.map (homOfLE hWV).op) h
  simp only [smul_eq_mul, map_mul] at hres
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at hres
  simpa only [smul_eq_mul] using hres

/-- Along a flat morphism `f`, the image under `f.appLE` of a nonzerodivisor on an affine open `U`
of the target is a nonzerodivisor on every open `V ⊆ f ⁻¹ᵁ U` of the source, affine or not. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isSMulRegular_appLE {Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) {b : Γ(Y, U)} (hb : IsSMulRegular Γ(Y, U) b) :
    IsSMulRegular Γ(X, V) (f.appLE U V e b) := by
  simpa [homOfLE_refl] using Scheme.isSMulRegular_map_of_forall_affineOpens (U := V) (V := V)
    le_rfl (a := f.appLE U V e b) fun W hWV ↦ by
      have hWU : W.val ≤ f ⁻¹ᵁ U := hWV.trans e
      have hres : X.presheaf.map (homOfLE hWV).op (f.appLE U V e b) = f.appLE U W.val hWU b := by
        rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
      rw [hres]
      let := (f.appLE U W.val hWU).hom.toAlgebra
      have : Module.Flat Γ(Y, U) Γ(X, W) := f.flat_appLE hU W.property hWU
      simpa only [RingHom.algebraMap_toAlgebra] using hb.of_flat (S := Γ(X, W))

/-- A nonzerodivisor on an affine open `U` restricts to a nonzerodivisor on every open subset
`V ⊆ U`, affine or not. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.isSMulRegular_map {U V : X.Opens}
    (hU : IsAffineOpen U) (hVU : V ≤ U) {a : Γ(X, U)} (ha : IsSMulRegular Γ(X, U) a) :
    IsSMulRegular Γ(X, V) (X.presheaf.map (homOfLE hVU).op a) := by
  have hres : (𝟙 X : X ⟶ X).appLE U V hVU a = X.presheaf.map (homOfLE hVU).op a := rfl
  simpa only [hres] using (𝟙 X : X ⟶ X).isSMulRegular_appLE hU hVU ha

/-- Along a flat morphism to an affine scheme, the pullback of a nonzerodivisor restricts to a
nonzerodivisor on every affine open of the source. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isSMulRegular_map_appTop {Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [Flat f] {b : Γ(Y, ⊤)} (hb : IsSMulRegular Γ(Y, ⊤) b) (U : X.affineOpens) :
    IsSMulRegular Γ(X, U) (X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op (f.appTop b)) := by
  have hres : f.appLE ⊤ U.val le_top b =
      X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op (f.appTop b) := by
    -- `appLE` is `app` followed by restriction, `appTop` is `app ⊤`, and `f ⁻¹ᵁ ⊤ = ⊤` holds by
    -- definition.
    rfl
  rw [← hres]
  exact f.isSMulRegular_appLE (isAffineOpen_top Y) le_top hb

/-- A nonzerodivisor `π` of a ring `R` is a nonzerodivisor among the global functions on
`Spec R`. -/
theorem _root_.AlgebraicGeometry.Scheme.isSMulRegular_ΓSpecIso_inv {R : Type u} [CommRing R]
    {π : R} (hπ : IsSMulRegular R π) :
    IsSMulRegular Γ(Spec (.of R), ⊤) ((Scheme.ΓSpecIso (.of R)).inv π) :=
  (TauCeti.isSMulRegular_map_iff (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv π).mpr hπ

/-- Along a flat morphism `f : X ⟶ Spec R`, the global sections of `X` form a torsion-free
`R`-module, for the algebra structure induced by `f`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isTorsionFree_appTop {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [Flat f] :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra
    Module.IsTorsionFree R Γ(X, ⊤) := by
  let := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra
  refine ⟨fun r hr c₁ c₂ hc ↦ ?_⟩
  -- The image of `r` is a nonzerodivisor on every affine open of `X`, hence on `X` itself.
  refine Scheme.isSMulRegular_map_of_forall_affineOpens le_rfl
    (fun W _ ↦ f.isSMulRegular_map_appTop (Scheme.isSMulRegular_ΓSpecIso_inv hr.left) W) ?_
  simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc

end TauCeti
