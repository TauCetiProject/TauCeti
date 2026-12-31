/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InvariantForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient.ClassSum
public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
public import TauCeti.RepresentationTheory.Continuous.Unitary.InvariantForm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Reconstruction
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Intertwining

/-!
# The Petersson product of algebraic modular forms

Let `V` be a definite space over a CM field (all signs `1`), so that `G_∞` is compact, and let `π`
be a finite-dimensional, strongly continuous, irreducible representation of `G_∞` on `W`, of
dimension `d`. An algebraic modular form `φ` of coefficients `π` and a linear form `ℓ` on `W` give
the scalar function `φ_ℓ(z, g) = ℓ(π(z)⁻¹ φ(g))` on `G = G_∞ × G_f`
(`Representation.adelicFunction`). This file computes integrals of such functions over `Γ_V \ G`,
for the Haar probability measure on `G_∞`, as class integrals and class sums over
`Γ_{V,f} \ G_f / K`. The integral over `G_∞` of `Φ(z, g) φ_ℓ(z, g)`, for `Φ(z, g) = L_g(ρ(z) c)`,
is `L_g(T φ(g))` for the Haar average `T` of the operator `w ↦ ℓ(w) c`; for `ρ = π` irreducible,
Schur orthogonality makes `T` a scalar.

For unitary `π` and the linear forms `⟪v, ·⟫`, this compares the Petersson product of the scalar
functions with the invariant pairing of algebraic modular forms.

## Main results

* `TauCeti.FramedHermitianSpace.integral_mul_adelicFunction_eq_classIntegral_of_average`: the
  integral of `Φ · φ_ℓ`, for `Φ(z, g) = L_g(ρ(z) c)` with any representation `ρ`, is
  `[K₀ : K]⁻¹` times the class integral of `g ↦ L_g(T φ(g))`, for an operator `T` given by its
  matrix coefficients `L(T w) = ∫ L(ρ(z) c) ℓ(π(z)⁻¹ w) dz`.
* `TauCeti.FramedHermitianSpace.integral_mul_adelicFunction_eq_classIntegral` and
  `TauCeti.FramedHermitianSpace.integral_mul_adelicFunction_eq_doubleCosetClassSum`: the integral
  of `Φ · φ_ℓ`, for `Φ(z, g) = L_g(π(z) c)` with linear forms `L_g`, is
  `ℓ(c) / (d [K₀ : K])` times the class integral, or the class sum, of `g ↦ L_g(φ(g))`.
* `TauCeti.FramedHermitianSpace.petersson_adelicFunction_eq_classIntegral` and
  `TauCeti.FramedHermitianSpace.petersson_adelicFunction_eq_algebraicModularFormsPairing`: the
  Petersson product of the scalar functions of two forms, as a class integral at any level and as a
  multiple of their invariant pairing.
* `TauCeti.FramedHermitianSpace.doubleCosetClassSum_inner_eq_mul_petersson`: for two forms of the
  same level and character and a unit vector, the class sum of the pointwise inner products is
  `d [K₀ : K]` times the Petersson product.
* `TauCeti.FramedHermitianSpace.levelClassInnerProductSpace_inner_eq_mul_petersson`: when the level
  is free, the class inner product itself is `d [K₀ : K]` times the Petersson product.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.

## Attribution

Adapted from `New.Space.integral_mul_eq_classIntegral` and
`New.Space.classSum_gramForm_eq_mul_petersson` in
`src/Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). The source treats the Weyl module of a dominant weight and its highest vector;
here the coefficients are any irreducible representation, with arbitrary vectors and linear forms.
`TauCeti.FramedHermitianSpace.integral_mul_adelicFunction_eq_classIntegral_of_average` is the
integration step of `New.Seesaw.integral_algFormCoeff_blockEmb` in
`src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` of the same repository and commit, there for
the restriction of a Weyl module to a block subgroup.
-/

public section

open MeasureTheory Measure Module NumberField Representation
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (V : FramedHermitianSpace E (1 : ι → ℤˣ))
  {W : Type*} [NormedAddCommGroup W]

local notation "H" => infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)
local notation "Gf" => finiteAdelicUnitaryGroup E ι
local notation "G" => adelicUnitaryGroup E (1 : ι → ℤˣ)
local notation "K₀" => integralAdelicUnitaryGroup E ι
local notation "quotHaar" => V.rationalPoints.cutoffMeasure (prodHaar E 1 (haarProb H))

section Linear

variable [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The integration formula against an averaged operator.** Let `π` be a finite-dimensional,
strongly continuous representation of `G_∞` on `W`, `ρ` a representation of `G_∞` on `W'`, `ℓ` a
linear form on `W`, `c ∈ W'`, and `T : W → W'` a linear map with
`L(T w) = ∫_{G_∞} L(ρ(z) c) ℓ(π(z)⁻¹ w) dz` for all `L` and `w`, the Haar average of
`w ↦ ℓ(w) c`. Let `φ` be an algebraic modular form of coefficients `π` and `Φ` an automorphic
function on `G` of the form `Φ(z, g) = L_g(ρ(z) c)` for linear forms `L_g` such that
`g ↦ L_g(T φ(g))` has an open right stabiliser. Then for every level `K`,
`∫_{Γ_V \ G} Φ φ_ℓ = [K₀ : K]⁻¹ · I_{Γ_{V,f},K}(g ↦ L_g(T φ(g)))`, where
`φ_ℓ(z, g) = ℓ(π(z)⁻¹ φ(g))` and `G_∞` has volume one. -/
theorem integral_mul_adelicFunction_eq_classIntegral_of_average (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (ρ : ContRepresentation ℂ H W') (ℓ : W →ₗ[ℂ] ℂ) (c : W') {T : W →ₗ[ℂ] W'}
    (hT : ∀ (L : W' →ₗ[ℂ] ℂ) w, ∫ z, L (ρ z c) * ℓ (π z⁻¹ w) ∂haarProb H = L (T w))
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)}
    (hφ : φ ∈ V.algebraicModularForms π.toRepresentation) {Φ : G → ℂ}
    (hΦ : V.IsAutomorphicFunction Φ) {L : Gf → W' →ₗ[ℂ] ℂ}
    (hΦL : ∀ g, Φ g = L (finitePart E 1 g) (ρ (infinitePart E 1 g) c))
    (hL : IsOpen (rightTranslationStabilizer (fun g ↦ L g (T (φ.val g))) : Set Gf))
    {K : Subgroup Gf} (hK : IsUnitaryLevel K) :
    ∫ g, Φ g * adelicFunction π.toRepresentation ℓ φ.val g ∂quotHaar =
      (K.relIndex K₀ : ℂ)⁻¹ * classIntegral V.finiteRationalPoints K fun g ↦ L g (T (φ.val g)) := by
  have h_slice (g : Gf) : ∫ z, Φ ((prodEquiv E 1).symm (z, g)) *
      adelicFunction π.toRepresentation ℓ φ.val ((prodEquiv E 1).symm (z, g)) ∂haarProb H =
        L g (T (φ.val g)) := by
    simp only [hΦL, adelicFunction_apply, finitePart_prodEquiv_symm, infinitePart_prodEquiv_symm,
      ContRepresentation.toRepresentation_apply]
    exact hT (L g) (φ.val g)
  -- The integrand is automorphic, as a product of two automorphic functions.
  have h_aut := hΦ.map₂ (V.isAutomorphicFunction_adelicFunction (ρ := π.toRepresentation) (L := ℓ)
    (fun w ↦ ℓ.continuous_of_finiteDimensional.comp (hπ w)) hφ) continuous_mul
  rw [V.integral_cutoffMeasure_eq_classIntegral (haarProb H) h_aut.continuous
    (fun _ hγ ↦ h_aut.rationalPoint_mul hγ) h_slice hL hK, Complex.real_smul]
  push_cast
  ring

omit [FiniteDimensional ℂ W] in
/-- **A level for `Φ` gives an open stabiliser.** In
`integral_mul_adelicFunction_eq_classIntegral_of_average`, if `Φ` is invariant under right
translation by an open subgroup `J` of `G_f`, then `g ↦ L_g(T φ(g))` has an open right stabiliser:
it contains `J ∩ U` for an open subgroup `U` fixing `φ`, since `L_g(T φ(g))` is the integral over
`G_∞` of `Φ(z, g) φ_ℓ(z, g)`. -/
theorem isOpen_rightTranslationStabilizer_of_average (π : ContRepresentation ℂ H W)
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] (ρ : ContRepresentation ℂ H W')
    (ℓ : W →ₗ[ℂ] ℂ) (c : W') {T : W →ₗ[ℂ] W'}
    (hT : ∀ (L : W' →ₗ[ℂ] ℂ) w, ∫ z, L (ρ z c) * ℓ (π z⁻¹ w) ∂haarProb H = L (T w))
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)}
    (hφ : φ ∈ V.algebraicModularForms π.toRepresentation) {Φ : G → ℂ} {L : Gf → W' →ₗ[ℂ] ℂ}
    (hΦL : ∀ g, Φ g = L (finitePart E 1 g) (ρ (infinitePart E 1 g) c)) {J : Subgroup Gf}
    (hJ : IsOpen (J : Set Gf)) (hΦJ : ∀ g, ∀ k ∈ J, Φ (g * ofFinite E 1 k) = Φ g) :
    IsOpen (rightTranslationStabilizer (fun g ↦ L g (T (φ.val g))) : Set Gf) := by
  obtain ⟨U, hU⟩ := (V.mem_algebraicModularForms_iff _).1 hφ
  refine Subgroup.isOpen_mono (H₁ := J ⊓ (U : Subgroup Gf))
    (fun k hk ↦ mem_rightTranslationStabilizer.2 fun g ↦ ?_) (hJ.inter U.isOpen)
  obtain ⟨hkJ, hkU⟩ := Subgroup.mem_inf.1 hk
  rw [hU k hkU g, ← hT, ← hT]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- `L_{gk}(ρ(z) c)` and `L_g(ρ(z) c)` are the values of `Φ` at `(z, g k)` and `(z, g)`.
  have h₁ := hΦL ((prodEquiv E 1).symm (z, g) * ofFinite E 1 k)
  have h₂ := hΦL ((prodEquiv E 1).symm (z, g))
  simp only [map_mul, finitePart_prodEquiv_symm, infinitePart_prodEquiv_symm, finitePart_ofFinite,
    infinitePart_ofFinite, mul_one] at h₁ h₂
  dsimp only
  rw [← h₁, ← h₂, hΦJ _ k hkJ]

/-- **The integration formula.** Let `ρ` be a finite-dimensional, strongly continuous, irreducible
representation of `G_∞` on `W`, of dimension `d`, and `φ` an algebraic modular form of coefficients
`ρ`. Let `Φ` be an automorphic function on `G` of the form `Φ(z, g) = L_g(ρ(z) c)` for a vector `c`
and linear forms `L_g`, such that `g ↦ L_g(φ(g))` has an open right stabiliser. Then for every
linear form `ℓ` and every level `K`,
`∫_{Γ_V \ G} Φ φ_ℓ = ℓ(c) / (d [K₀ : K]) · I_{Γ_{V,f},K}(g ↦ L_g(φ(g)))`, where
`φ_ℓ(z, g) = ℓ(ρ(z)⁻¹ φ(g))` and `G_∞` has volume one. -/
theorem integral_mul_adelicFunction_eq_classIntegral (ρ : Representation ℂ H W)
    (hρ : ∀ w, Continuous fun z ↦ ρ z w) (hi : ρ.IsIrreducible)
    (ℓ : W →ₗ[ℂ] ℂ) (c : W)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularForms ρ) {Φ : G → ℂ}
    (hΦ : V.IsAutomorphicFunction Φ) {L : Gf → W →ₗ[ℂ] ℂ}
    (hΦL : ∀ g, Φ g = L (finitePart E 1 g) (ρ (infinitePart E 1 g) c))
    (hL : IsOpen (rightTranslationStabilizer (fun g ↦ L g (φ.val g)) : Set Gf))
    {K : Subgroup Gf} (hK : IsUnitaryLevel K) :
    ∫ g, Φ g * adelicFunction ρ ℓ φ.val g ∂quotHaar =
      ℓ c / (finrank ℂ W * K.relIndex K₀) *
        classIntegral V.finiteRationalPoints K fun g ↦ L g (φ.val g) := by
  obtain ⟨π, rfl⟩ : ∃ π : ContRepresentation ℂ H W, π.toRepresentation = ρ :=
    ⟨ρ.toContRepresentation, toContRepresentation_toRepresentation ρ⟩
  simp only [ContRepresentation.toRepresentation_apply] at hρ hΦL
  -- By Schur orthogonality the Haar average of `w ↦ ℓ(w) c` is `ℓ(c) / d` times the identity.
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (finrank ℂ W : ℂ)⁻¹ * ℓ c := ⟨_, rfl⟩
  have h_fun : (fun g ↦ L g ((a • LinearMap.id : W →ₗ[ℂ] W) (φ.val g))) =
      a • fun g ↦ L g (φ.val g) := by
    ext g
    simp
  have h := V.integral_mul_adelicFunction_eq_classIntegral_of_average π hρ π ℓ c
    (T := a • LinearMap.id) (fun L' w ↦ by
      rw [π.integral_mul_eq_finrank_inv_mul hρ hi L' ℓ w c]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, ha]) hφ hΦ hΦL
    (by rw [h_fun]; exact Subgroup.isOpen_mono (rightTranslationStabilizer_le_comp _ (a • ·)) hL) hK
  rw [h, h_fun, classIntegral_smul, smul_eq_mul, ha]
  ring

/-- **The integration formula at a level fixing the integrand.** In
`integral_mul_adelicFunction_eq_classIntegral`, if right translation by the level `K` fixes
`g ↦ L_g(φ(g))`, then `∫_{Γ_V \ G} Φ φ_ℓ = ℓ(c) / (d [K₀ : K]) · S_{Γ_{V,f},K}(g ↦ L_g(φ(g)))`,
the class sum weighted by the inverse orders of the groups `Γ_{V,f} ∩ g K g⁻¹`. -/
theorem integral_mul_adelicFunction_eq_doubleCosetClassSum (ρ : Representation ℂ H W)
    (hρ : ∀ w, Continuous fun z ↦ ρ z w) (hi : ρ.IsIrreducible)
    (ℓ : W →ₗ[ℂ] ℂ) (c : W)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularForms ρ) {Φ : G → ℂ}
    (hΦ : V.IsAutomorphicFunction Φ) {L : Gf → W →ₗ[ℂ] ℂ}
    (hΦL : ∀ g, Φ g = L (finitePart E 1 g) (ρ (infinitePart E 1 g) c))
    {K : Subgroup Gf} (hK : IsUnitaryLevel K)
    (hL : K ≤ rightTranslationStabilizer (fun g ↦ L g (φ.val g))) :
    ∫ g, Φ g * adelicFunction ρ ℓ φ.val g ∂quotHaar =
      ℓ c / (finrank ℂ W * K.relIndex K₀) *
        doubleCosetClassSum V.finiteRationalPoints K fun g ↦ L g (φ.val g) := by
  rw [V.integral_mul_adelicFunction_eq_classIntegral ρ hρ hi ℓ c hφ hΦ hΦL
    (Subgroup.isOpen_mono hL hK.isOpen) hK, classIntegral_eq_doubleCosetClassSum hL]

end Linear

section Unitary

variable [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The Petersson product as a class integral.** Let `π` be a finite-dimensional, strongly
continuous, irreducible unitary representation of `G_∞`, of dimension `d`, and `φ, φ'` algebraic
modular forms of coefficients `π`. For vectors `u, v` let `φ_u(z, g) = ⟪u, π(z)⁻¹ φ(g)⟫`. Then for
every level `K`, `⟨φ_u, φ'_v⟩ = ⟪v, u⟫ / (d [K₀ : K]) · I_{Γ_{V,f},K}(g ↦ ⟪φ(g), φ'(g)⟫)`, the
Petersson product being taken over `Γ_V \ G` with `G_∞` of volume one. -/
theorem petersson_adelicFunction_eq_classIntegral (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : π.toRepresentation.IsIrreducible) (u v : W)
    {φ φ' : coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)}
    (hφ : φ ∈ V.algebraicModularForms π.toRepresentation)
    (hφ' : φ' ∈ V.algebraicModularForms π.toRepresentation)
    {K : Subgroup Gf} (hK : IsUnitaryLevel K) :
    petersson quotHaar (adelicFunction π.toRepresentation (innerSL ℂ u).toLinearMap φ.val)
        (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ'.val) =
      ⟪v, u⟫_ℂ / (finrank ℂ W * K.relIndex K₀) *
        classIntegral V.finiteRationalPoints K fun g ↦ ⟪φ.val g, φ'.val g⟫_ℂ := by
  have h_cont : Continuous (adelicFunction π.toRepresentation (innerSL ℂ u).toLinearMap φ.val) :=
    continuous_adelicFunction _ _ (fun w ↦ (innerSL ℂ u).continuous.comp (hπ w))
      (V.isLocallyConstant_val_of_mem_algebraicModularForms _ hφ)
  have h := V.integral_mul_adelicFunction_eq_classIntegral π.toRepresentation
    (by simpa only [ContRepresentation.toRepresentation_apply] using hπ) hi
    (innerSL ℂ v).toLinearMap u hφ'
    ⟨Complex.continuous_conj.comp h_cont,
      fun γ hγ g ↦ congrArg conj (adelicFunction_rationalPoint_mul _ _ φ.property hγ g)⟩
    (L := fun g ↦ (innerSL ℂ (φ.val g)).toLinearMap)
    (fun g ↦ by
      rw [Function.comp_apply, π.adelicFunction_innerSL_apply hu, inner_conj_symm]
      simp)
    (isOpen_rightTranslationStabilizer_apply_coindV (B := innerₛₗ ℂ)
      (by rwa [← V.algebraicModularForms_def])
      (by rwa [← V.algebraicModularForms_def])) hK
  simpa only [petersson_def, Function.comp_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply] using h

/-- **The Petersson product is a multiple of the invariant pairing.** For algebraic modular forms
`φ, φ'` of irreducible unitary coefficients of dimension `d` and vectors `u, v`,
`⟨φ_u, φ'_v⟩ = (⟪v, u⟫ / d) ⟨φ, φ'⟩`, where the pairing on the right is
`algebraicModularFormsPairing` for the inner product of `W`. -/
theorem petersson_adelicFunction_eq_algebraicModularFormsPairing (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : π.toRepresentation.IsIrreducible) (u v : W)
    (φ φ' : (V.algebraicModularForms π.toRepresentation).toSubmodule) :
    petersson quotHaar (adelicFunction π.toRepresentation (innerSL ℂ u).toLinearMap φ.val.val)
        (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ'.val.val) =
      ⟪v, u⟫_ℂ / finrank ℂ W *
        V.algebraicModularFormsPairing π.toRepresentation (innerₛₗ ℂ)
          (V.isInvariantSesqForm_coefficientRep hu.isInvariantSesqForm_innerₛₗ) φ φ' := by
  rw [V.petersson_adelicFunction_eq_classIntegral π hπ hu hi u v φ.property φ'.property
    (isUnitaryLevel_integralAdelicUnitaryGroup E ι), algebraicModularFormsPairing_apply,
    Subgroup.relIndex_self, Nat.cast_one, mul_one, finiteRationalPoints_def]
  simp only [innerₛₗ_apply_apply]

/-- **The class sum of the pointwise inner products is a multiple of the Petersson product.** Let
`φ, φ'` be algebraic modular forms of irreducible unitary coefficients of dimension `d`, both of
level `(K, χ)` for a character `χ` of `K`, and let `v` be a unit vector. Then
`S_{Γ_{V,f},K}(g ↦ ⟪φ(g), φ'(g)⟫) = d [K₀ : K] ⟨φ_v, φ'_v⟩`. -/
theorem doubleCosetClassSum_inner_eq_mul_petersson (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : π.toRepresentation.IsIrreducible) {v : W} (hv : ‖v‖ = 1)
    {K : Subgroup Gf} (hK : IsUnitaryLevel K) {χ : K →* ℂ}
    {φ φ' : coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel π.toRepresentation K χ)
    (hφ' : φ' ∈ V.algebraicModularFormsOfLevel π.toRepresentation K χ) :
    doubleCosetClassSum V.finiteRationalPoints K (fun g ↦ ⟪φ.val g, φ'.val g⟫_ℂ) =
      finrank ℂ W * K.relIndex K₀ *
        petersson quotHaar (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val)
          (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ'.val) := by
  have hχ (k : K) {g : Gf} (hg : φ.val g ≠ 0) : ‖χ k‖ = 1 :=
    (V.isOfFinOrder_apply_of_mem_algebraicModularFormsOfLevel hK.isCompact hφ hg k).norm_eq_one
  rw [mem_algebraicModularFormsOfLevel_iff] at hφ hφ'
  have hK_fix : K ≤ rightTranslationStabilizer fun g ↦ ⟪φ.val g, φ'.val g⟫_ℂ := fun k hk ↦
    mem_rightTranslationStabilizer.2 fun g ↦ by
      rw [hφ.2 ⟨k, hk⟩, hφ'.2 ⟨k, hk⟩]
      obtain hg | hg := eq_or_ne (φ.val g) 0
      · simp [hg]
      · rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, hχ _ hg,
          RCLike.ofReal_one, one_pow, one_mul]
  have hd : (finrank ℂ W : ℂ) ≠ 0 := Representation.IsIrreducible.natCast_finrank_ne_zero hi
  have hr : (K.relIndex K₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.relIndex_ne_zero
  rw [V.petersson_adelicFunction_eq_classIntegral π hπ hu hi v v hφ.1 hφ'.1 hK,
    classIntegral_eq_doubleCosetClassSum hK_fix, inner_self_eq_norm_sq_to_K, hv]
  simp [field]

/-- **The class inner product equals `d [K₀ : K]` times the Petersson product.** On a definite
space, for a free unitary level `K` with character `χ`, irreducible unitary coefficients `π` of
dimension `d`, and a unit vector `v`, the class inner product of two forms `f, g` of level `(K, χ)`
is `d [K₀ : K]` times the Petersson product of their scalar functions `f_v, g_v`. -/
theorem levelClassInnerProductSpace_inner_eq_mul_petersson (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : π.toRepresentation.IsIrreducible) {v : W} (hv : ‖v‖ = 1)
    {K : Subgroup Gf} (hK : IsUnitaryLevel K) {χ : K →* ℂ}
    [Fintype (DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf) (K : Set Gf))]
    (hfree : ∀ q : DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf) (K : Set Gf),
      Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) = 1)
    (f g : V.algebraicModularFormsOfLevel π.toRepresentation K χ) :
    letI := V.levelClassNormedAddCommGroup π.toRepresentation K χ
    letI := V.levelClassInnerProductSpace π.toRepresentation K χ
    ⟪f, g⟫_ℂ = finrank ℂ W * K.relIndex K₀ *
      petersson quotHaar (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap f.val.val)
        (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap g.val.val) := by
  rw [V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum π.toRepresentation K χ f g hfree]
  exact V.doubleCosetClassSum_inner_eq_mul_petersson π hπ hu hi hv hK f.prop g.prop

end Unitary

end TauCeti.FramedHermitianSpace
