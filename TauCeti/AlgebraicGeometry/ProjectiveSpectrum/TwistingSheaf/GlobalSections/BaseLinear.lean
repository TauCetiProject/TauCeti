/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-!
# Linearity of the global sections `r / 1` of the twisting sheaves over the base ring

Let `A = ⨁ᵢ 𝒜 i` be an `ℕ`-graded `R`-algebra, and let `Proj A` be a scheme over `Spec R` whose
structure morphism is the coefficient map `AlgebraicGeometry.Proj.toSpecCoeff`. The base ring then
acts on the global sections of every twisting sheaf `𝒪(n)` through that structure morphism, and the
map `r ↦ r / 1` from `A_j` to `Γ(Proj A, 𝒪(n))` is `R`-linear
(`AlgebraicGeometry.Proj.toTwistingSheaf_top_smul`). When this map is bijective it is an
`R`-linear isomorphism `A_j ≃ₗ[R] Γ(Proj A, 𝒪(j))`
(`AlgebraicGeometry.Proj.linearEquivTwistingSheafTop`). This applies to every `Proj` model whose
structure morphism is the coefficient map, such as projective space and projective Weierstrass
models.
-/

public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Proj

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜] [(Proj 𝒜).Over (Spec (.of R))]

/-- The global sections `r / 1` of `𝒪(n)` on `Proj A` are linear over the base ring, when the
structure morphism of `Proj A` over `Spec R` is the coefficient map `toSpecCoeff`. -/
theorem toTwistingSheaf_top_smul (hO : Proj 𝒜 ↘ Spec (.of R) = toSpecCoeff 𝒜) {n : ℤ} {j : ℕ}
    (h : (j : ℤ) = n) (c : R) (r : 𝒜 j) :
    toTwistingSheaf 𝒜 h ⊤ (c • r) = c • toTwistingSheaf 𝒜 h ⊤ r := by
  rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.baseRingToGlobalSections_apply, hO,
    toSpecCoeff_appTop_smul_toTwistingSheaf]

/-- **The global sections of `𝒪(j)` as an `R`-module**: if the map `r ↦ r / 1` from `A_j` to
`Γ(Proj A, 𝒪(j))` is bijective, it is an `R`-linear isomorphism, for the structure morphism of
`Proj A` over `Spec R` the coefficient map `toSpecCoeff`. -/
def linearEquivTwistingSheafTop (hO : Proj 𝒜 ↘ Spec (.of R) = toSpecCoeff 𝒜) {j : ℕ}
    (hbij : Function.Bijective (toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤)) :
    𝒜 j ≃ₗ[R] Γ(twistingSheaf 𝒜 j, ⊤) :=
  LinearEquiv.ofBijective
    { toFun := toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤
      map_add' := map_add _
      map_smul' := toTwistingSheaf_top_smul hO rfl }
    hbij

@[simp]
theorem linearEquivTwistingSheafTop_apply (hO : Proj 𝒜 ↘ Spec (.of R) = toSpecCoeff 𝒜) {j : ℕ}
    (hbij : Function.Bijective (toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤)) (r : 𝒜 j) :
    linearEquivTwistingSheafTop hO hbij r = toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ r :=
  (rfl)

/-- The inverse of `linearEquivTwistingSheafTop` recovers the form `r` from the global section
`r / 1`. -/
@[simp]
theorem linearEquivTwistingSheafTop_symm_toTwistingSheaf
    (hO : Proj 𝒜 ↘ Spec (.of R) = toSpecCoeff 𝒜) {j : ℕ}
    (hbij : Function.Bijective (toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤)) (r : 𝒜 j) :
    (linearEquivTwistingSheafTop hO hbij).symm (toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ r) = r :=
  (linearEquivTwistingSheafTop hO hbij).symm_apply_apply r

/-- Every global section `s` of `𝒪(j)` is the section `r / 1` of the form `r` that the inverse of
`linearEquivTwistingSheafTop` assigns to it. -/
@[simp]
theorem toTwistingSheaf_linearEquivTwistingSheafTop_symm
    (hO : Proj 𝒜 ↘ Spec (.of R) = toSpecCoeff 𝒜) {j : ℕ}
    (hbij : Function.Bijective (toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤))
    (s : Γ(twistingSheaf 𝒜 j, ⊤)) :
    toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ ((linearEquivTwistingSheafTop hO hbij).symm s) = s :=
  (linearEquivTwistingSheafTop hO hbij).apply_symm_apply s

end AlgebraicGeometry.Proj
