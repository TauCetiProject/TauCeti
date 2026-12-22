/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InvariantForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient.ClassSum
public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Reconstruction
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The Petersson product of algebraic modular forms

Let `V` be a definite space over a CM field (all signs `1`), so that `G_∞` is compact, and let `π`
be a finite-dimensional, strongly continuous, irreducible representation of `G_∞` on `W`, of
dimension `d`. An algebraic modular form `φ` of coefficients `π` and a linear form `ℓ` on `W` give
the scalar function `φ_ℓ(z, g) = ℓ(π(z)⁻¹ φ(g))` on `G = G_∞ × G_f`
(`Representation.adelicFunction`). This file computes integrals of such functions over `Γ_V \ G`,
for the Haar probability measure on `G_∞`, as class integrals and class sums over
`Γ_{V,f} \ G_f / K`. Schur orthogonality evaluates the integral over `G_∞`.

For unitary `π` and the linear forms `⟪v, ·⟫`, this compares the Petersson product of the scalar
functions with the invariant pairing of algebraic modular forms.

## Main results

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

/-- **The integration formula.** Let `π` be a finite-dimensional, strongly continuous, irreducible
representation of `G_∞` on `W`, of dimension `d`, and `φ` an algebraic modular form of coefficients
`π`. Let `Φ` be an automorphic function on `G` of the form `Φ(z, g) = L_g(π(z) c)` for a vector `c`
and linear forms `L_g`, such that `g ↦ L_g(φ(g))` has an open right stabiliser. Then for every
linear form `ℓ` and every level `K`,
`∫_{Γ_V \ G} Φ φ_ℓ = ℓ(c) / (d [K₀ : K]) · I_{Γ_{V,f},K}(g ↦ L_g(φ(g)))`, where
`φ_ℓ(z, g) = ℓ(π(z)⁻¹ φ(g))` and `G_∞` has volume one. -/
theorem integral_mul_adelicFunction_eq_classIntegral (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hi : π.toRepresentation.IsIrreducible)
    (ℓ : W →ₗ[ℂ] ℂ) (c : W)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)}
    (hφ : φ ∈ V.algebraicModularForms π.toRepresentation) {Φ : G → ℂ}
    (hΦ : V.IsAutomorphicFunction Φ) {L : Gf → W →ₗ[ℂ] ℂ}
    (hΦL : ∀ g, Φ g = L (finitePart E 1 g) (π (infinitePart E 1 g) c))
    (hL : IsOpen (rightTranslationStabilizer (fun g ↦ L g (φ.val g)) : Set Gf))
    {K : Subgroup Gf} (hK : IsUnitaryLevel K) :
    ∫ g, Φ g * adelicFunction π.toRepresentation ℓ φ.val g ∂quotHaar =
      ℓ c / (finrank ℂ W * K.relIndex K₀) *
        classIntegral V.finiteRationalPoints K fun g ↦ L g (φ.val g) := by
  set f : Gf → ℂ := fun g ↦ L g (φ.val g)
  set a : ℂ := (finrank ℂ W : ℂ)⁻¹ * ℓ c with ha
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  -- Schur orthogonality on `G_∞`.
  have h_slice (g : Gf) : ∫ z, Φ ((prodEquiv E 1).symm (z, g)) *
      adelicFunction π.toRepresentation ℓ φ.val ((prodEquiv E 1).symm (z, g)) ∂haarProb H =
        a * f g := by
    simp only [hΦL, adelicFunction_apply, finitePart_prodEquiv_symm, infinitePart_prodEquiv_symm,
      ContRepresentation.toRepresentation_apply]
    exact π.integral_mul_eq_finrank_inv_mul hπ hi (L g) ℓ (φ.val g) c
  have h_cont : Continuous fun g ↦ Φ g * adelicFunction π.toRepresentation ℓ φ.val g :=
    hΦ.continuous.mul (continuous_adelicFunction _ ℓ
      (fun w ↦ ℓ.continuous_of_finiteDimensional.comp (hπ w))
      (V.isLocallyConstant_val_of_mem_algebraicModularForms _ hφ))
  have h_left (γ) (hγ : γ ∈ V.rationalPoints) (g) :
      Φ (γ * g) * adelicFunction π.toRepresentation ℓ φ.val (γ * g) =
        Φ g * adelicFunction π.toRepresentation ℓ φ.val g := by
    rw [hΦ.rationalPoint_mul hγ, adelicFunction_rationalPoint_mul _ ℓ φ.property hγ]
  obtain ha0 | ha0 := eq_or_ne a 0
  · -- Both sides vanish.
    have h := V.integral_cutoffMeasure_eq_doubleCosetClassSum (haarProb H) h_cont h_left (f := 0)
      (fun g ↦ by rw [h_slice, ha0, zero_mul, Pi.zero_apply]) hK
      fun k _ ↦ mem_rightTranslationStabilizer.2 fun _ ↦ by simp
    have hℓ : ℓ c = 0 := (mul_eq_zero.1 ha0).resolve_left
      (inv_ne_zero (Representation.IsIrreducible.natCast_finrank_ne_zero hi))
    rw [h, hℓ, doubleCosetClassSum_def]
    simp
  · have h := V.integral_cutoffMeasure_eq_classIntegral (haarProb H) (h_cont.const_mul a⁻¹)
      (fun γ hγ g ↦ congrArg (a⁻¹ * ·) (h_left γ hγ g)) (f := f)
      (fun g ↦ by rw [integral_const_mul, h_slice, inv_mul_cancel_left₀ ha0]) hL hK
    rw [integral_const_mul, inv_mul_eq_iff_eq_mul₀ ha0] at h
    rw [h, Complex.real_smul, ha]
    push_cast
    ring

/-- **The integration formula at a level fixing the integrand.** In
`integral_mul_adelicFunction_eq_classIntegral`, if right translation by the level `K` fixes
`g ↦ L_g(φ(g))`, then `∫_{Γ_V \ G} Φ φ_ℓ = ℓ(c) / (d [K₀ : K]) · S_{Γ_{V,f},K}(g ↦ L_g(φ(g)))`,
the class sum weighted by the inverse orders of the groups `Γ_{V,f} ∩ g K g⁻¹`. -/
theorem integral_mul_adelicFunction_eq_doubleCosetClassSum (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hi : π.toRepresentation.IsIrreducible)
    (ℓ : W →ₗ[ℂ] ℂ) (c : W)
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)}
    (hφ : φ ∈ V.algebraicModularForms π.toRepresentation) {Φ : G → ℂ}
    (hΦ : V.IsAutomorphicFunction Φ) {L : Gf → W →ₗ[ℂ] ℂ}
    (hΦL : ∀ g, Φ g = L (finitePart E 1 g) (π (infinitePart E 1 g) c))
    {K : Subgroup Gf} (hK : IsUnitaryLevel K)
    (hL : K ≤ rightTranslationStabilizer (fun g ↦ L g (φ.val g))) :
    ∫ g, Φ g * adelicFunction π.toRepresentation ℓ φ.val g ∂quotHaar =
      ℓ c / (finrank ℂ W * K.relIndex K₀) *
        doubleCosetClassSum V.finiteRationalPoints K fun g ↦ L g (φ.val g) := by
  rw [V.integral_mul_adelicFunction_eq_classIntegral π hπ hi ℓ c hφ hΦ hΦL
    (Subgroup.isOpen_mono hL hK.isOpen) hK, classIntegral_eq_doubleCosetClassSum hL]

end Linear

section Unitary

variable [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
/-- For a unitary representation `π` of `G_∞`, the coefficient representation `γ ↦ π((x⁻¹ γ x)_∞)`
of the rational points preserves the inner product. -/
theorem isInvariantSesqForm_coefficientRep_innerₛₗ {π : ContRepresentation ℂ H W}
    (hu : π.IsUnitary) :
    IsInvariantSesqForm (V.coefficientRep π.toRepresentation) (innerₛₗ ℂ) :=
  isInvariantSesqForm_iff.2 fun γ x y ↦ by
    simpa only [coefficientRep_apply, ContRepresentation.toRepresentation_apply,
      innerₛₗ_apply_apply] using hu.inner_map_map _ x y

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
  have h := V.integral_mul_adelicFunction_eq_classIntegral π hπ hi (innerSL ℂ v).toLinearMap u hφ'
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
          (V.isInvariantSesqForm_coefficientRep_innerₛₗ hu) φ φ' := by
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
  rw [mem_algebraicModularFormsOfLevel_iff] at hφ hφ'
  -- `K` is compact and the stabiliser of `φ` is open, so a power of `k` fixes `φ`.
  have hχ (k : K) {g : Gf} (hg : φ.val g ≠ 0) : ‖χ k‖ = 1 := by
    have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact
      ((V.mem_algebraicModularForms_iff_isOpen _).1 hφ.1) hK.isCompact
    have h_index : ((rightTranslationStabilizer φ.val).subgroupOf K).index ≠ 0 :=
      Subgroup.relIndex_ne_zero
    obtain ⟨m, hm, -, hkm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h_index k
    have h := hφ.2 (k ^ m) g
    rw [mem_rightTranslationStabilizer.1 (Subgroup.mem_subgroupOf.1 hkm) g, map_pow] at h
    exact IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2
      ⟨m, hm, smul_left_injective ℂ hg (h.symm.trans (one_smul ℂ _).symm)⟩)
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

end Unitary

end TauCeti.FramedHermitianSpace
