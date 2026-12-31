/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Flath
public import TauCeti.RepresentationTheory.Tensor.Restricted.SesquilinearForm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local invariant pairings of a representation of the finite adelic points

Let `R` be a Dedekind domain with fraction field `K` whose completed local rings are compact, for
instance the ring of integers of a number field, and let `G = Spec H` be an affine group of finite
type over `K`. Let `τ` be an irreducible admissible representation of the group `G(𝔸_{K,f})` of
finite adelic points over an algebraically closed field `k` of characteristic zero with an
involution, for instance `ℂ`. By Flath's theorem `τ` is the restricted tensor product of its local
factors `τ_v` with respect to reference vectors, which are spherical for almost all `v`.

Let `B` be a `G(𝔸_{K,f})`-invariant sesquilinear form on `τ`, for instance the Petersson product on
the finite part of a cuspidal automorphic representation, and let `u` be the image of the pure
tensor of the reference vectors. Suppose that `B u u ≠ 0`, as for a definite form. This file defines
the *local pairing* `⟨·, ·⟩_v` on `τ_v`, the invariant form with the value `1` on the reference
vector, and proves that `B` is the product of the local pairings on pure tensors:

`B (⨂ₜ x_v) (⨂ₜ y_v) = B u u * ∏ᶠ v, ⟨x_v, y_v⟩_v`.

If `B` is positive definite, so are the local pairings. They do not depend on `B`: the local pairing
at `v` is the only invariant form on `τ_v` with the value `1` on the reference vector.

The space of `τ_v` is by construction a subspace of `τ`, spanned by the translates of `u` under
`G(K_v)`. The local pairing is defined as the restriction of `B` to this subspace, divided by
`B u u`.

## Main definitions

* `TauCeti.AdelicPoints.localPairing`: the local pairing at a finite place.

## Main results

* `TauCeti.AdelicPoints.isInvariantSesqForm_localPairing`: it is invariant under `G(K_v)`.
* `TauCeti.AdelicPoints.isPosDef_localPairing`: it is positive definite if `B` is.
* `TauCeti.AdelicPoints.eq_localPairing`, `TauCeti.AdelicPoints.exists_pos_eq_smul_localPairing`:
  uniqueness, with the normalisation at the reference vector, and up to a positive scalar.
* `TauCeti.AdelicPoints.apply_tensorEquiv_tprod_tprod`: `B` is the product of the local pairings on
  pure tensors.
* `TauCeti.IntegralModel.SIntegerModel.isInvariantSesqForm_restrictedTensor_iff`: invariance under
  the finite adelic points is invariance under the restricted product, so that the results of
  `TauCeti.RepresentationTheory.Tensor.Restricted.SesquilinearForm` apply to any restricted tensor
  product of representations of the `G(K_v)`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
-/

public section

noncomputable section

open Filter IsDedekindDomain Representation
open scoped RestrictedProduct

namespace TauCeti

open IntegralModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (HeightOneSpectrum R)]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {H : Type u} [CommRing H] [HopfAlgebra K H]

/-- A sesquilinear form on a restricted tensor product of representations of the local points is
invariant under the finite adelic points exactly when it is invariant under the restricted product
of the local points. -/
theorem IntegralModel.SIntegerModel.isInvariantSesqForm_restrictedTensor_iff {A : Type*}
    [CommRing A] [StarRing A] {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)]
    [∀ v, Module A (W v)] {ρ : ∀ v, Representation A (AdelicPoints.LocalPoints R K H v) (W v)}
    {w : ∀ v, W v} {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (hS : S.Finite)
    (hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, ρ v g (w v) = w v)
    {B : RestrictedTensor A W w →ₗ⋆[A] RestrictedTensor A W w →ₗ[A] A} :
    IsInvariantSesqForm (M.restrictedTensor hS ρ w hw) B ↔
      IsInvariantSesqForm (Representation.restrictedTensor ρ w hw) B := by
  rw [M.restrictedTensor_def]
  exact isInvariantSesqForm_comp_iff_of_surjective
    (M.restrictedProductContinuousMulEquiv hS).surjective

namespace AdelicPoints

variable [Algebra.FiniteType K H] {U : Type*} [AddCommGroup U]

section Field

variable {k : Type*} [Field k] [StarRing k] [Module k U]
  (τ : Representation k (FiniteAdelicPoints R K H) U) (B : U →ₗ⋆[k] U →ₗ[k] k)
  (v : HeightOneSpectrum R)

/-- **The local pairing at the finite place `v`** of a sesquilinear form `B` on a representation `τ`
of the finite adelic points: the restriction of `B` to the space of the local factor of `τ` at `v`,
divided by the value of `B` at the reference vector. -/
def localPairing : localFactorSpace τ v →ₗ⋆[k] localFactorSpace τ v →ₗ[k] k :=
  (B (factorizableVector τ) (factorizableVector τ))⁻¹ •
    B.domRestrict₁₂ (localFactorSpace τ v) (localFactorSpace τ v)

/-- The values of the local pairing. -/
theorem localPairing_apply (x y : localFactorSpace τ v) :
    localPairing τ B v x y = (B (factorizableVector τ) (factorizableVector τ))⁻¹ * B x y :=
  (rfl)

variable {τ B}

/-- The local pairing has the value `1` on the reference vector. -/
theorem localPairing_localFactorRef (h : B (factorizableVector τ) (factorizableVector τ) ≠ 0) :
    localPairing τ B v (localFactorRef τ v) (localFactorRef τ v) = 1 := by
  rw [localPairing_apply, coe_localFactorRef, inv_mul_cancel₀ h]

/-- **The local pairing is invariant** under `G(K_v)`, if the form on `τ` is invariant. -/
theorem isInvariantSesqForm_localPairing (hB : IsInvariantSesqForm τ B) :
    IsInvariantSesqForm (localFactor τ v) (localPairing τ B v) :=
  isInvariantSesqForm_iff.2 fun g x y ↦ by
    obtain ⟨z, rfl, hz⟩ := exists_finiteLocalProjection_eq_and_forall_ne 1 v g
    simp only [map_one] at hz
    simp only [localPairing_apply, coe_localFactor_apply τ hz, hB.apply]

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

omit [DecidableEq (HeightOneSpectrum R)] [StarRing k] in
variable (k) in
/-- The local points have a compact open subgroup of invertible pro-order in `k`. -/
private theorem exists_openSubgroup_isCompact [CharZero k] (v : HeightOneSpectrum R) :
    ∃ J : OpenSubgroup (LocalPoints R K H v), IsCompact (J : Set (LocalPoints R K H v)) ∧
      HasUnitProOrder k J :=
  let ⟨J⟩ := nonempty_compactOpenSubgroup_localPoints (H := H) v
  have := isCompact_iff_compactSpace.1 J.isCompact
  ⟨J.toOpenSubgroup, J.isCompact, hasUnitProOrder_of_algebra ℚ⟩

variable [CharZero k] [IsAlgClosed k] [IsAdmissible τ] [τ.IsIrreducible]

/-- **Uniqueness of the local pairing.** If `B` is an invariant form on `τ` which does not vanish at
the reference vector, then the local pairing at `v` is the only invariant sesquilinear form on the
local factor of `τ` at `v` with the value `1` on the reference vector. -/
theorem eq_localPairing (hB : IsInvariantSesqForm τ B)
    (h : B (factorizableVector τ) (factorizableVector τ) ≠ 0)
    {C : localFactorSpace τ v →ₗ⋆[k] localFactorSpace τ v →ₗ[k] k}
    (hC : IsInvariantSesqForm (localFactor τ v) C)
    (hC1 : C (localFactorRef τ v) (localFactorRef τ v) = 1) : C = localPairing τ B v := by
  have h1 := localPairing_localFactorRef v h
  obtain ⟨c, rfl⟩ := (isInvariantSesqForm_localPairing v hB).exists_eq_smul
    (exists_openSubgroup_isCompact k v) (fun h0 ↦ by simp [h0] at h1) hC
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h1, smul_eq_mul, mul_one] at hC1
  rw [hC1, one_smul]

/-- **Factorization of an invariant form into local pairings.** Let `B` be an invariant sesquilinear
form on an irreducible admissible representation `τ` of `G(𝔸_{K,f})` over an algebraically closed
field of characteristic zero, let the `𝒪_v` be compact, and let `u` be the image of the pure tensor
of the reference vectors. If `B u u ≠ 0`, then on the images of pure tensors under Flath's
factorization, `B` is `B u u` times the product of the local pairings. -/
theorem apply_tensorEquiv_tprod_tprod (hB : IsInvariantSesqForm τ B)
    (h : B (factorizableVector τ) (factorizableVector τ) ≠ 0) {S : Set (HeightOneSpectrum R)}
    (M : SIntegerModel R K H S) (hS : S.Finite) {x y : ∀ v, localFactorSpace τ v}
    (hx : {v | x v ≠ localFactorRef τ v}.Finite) (hy : {v | y v ≠ localFactorRef τ v}.Finite) :
    B (tensorEquiv τ M hS (RestrictedTensor.tprod k (localFactorRef τ) x hx))
        (tensorEquiv τ M hS (RestrictedTensor.tprod k (localFactorRef τ) y hy)) =
      B (factorizableVector τ) (factorizableVector τ) * ∏ᶠ v, localPairing τ B v (x v) (y v) := by
  have h1 (v : HeightOneSpectrum R) := localPairing_localFactorRef v h
  let e := (tensorEquiv τ M hS).toIntertwiningMap
  have h2 := ((M.isInvariantSesqForm_restrictedTensor_iff hS _).1
    (hB.comp_compl₂ e e)).apply_tprod_mul_finprod (exists_openSubgroup_isCompact k)
      (fun v ↦ isInvariantSesqForm_localPairing v hB) (.of_forall h1) hx hy
      (f' := localFactorRef τ) (g' := localFactorRef τ) (by simp) (by simp)
  simpa [e, h1] using h2

end Field

/-- **The local pairing of a positive definite form is positive definite.** -/
theorem isPosDef_localPairing {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 U]
    {τ : Representation 𝕜 (FiniteAdelicPoints R K H) U} (B : U →ₗ⋆[𝕜] U →ₗ[𝕜] 𝕜) [B.IsPosDef]
    (v : HeightOneSpectrum R) : (localPairing τ B v).IsPosDef := by
  have : (B.domRestrict₁₂ (localFactorSpace τ v) (localFactorSpace τ v)).IsPosDef :=
    .comp_compl₂ B (localFactorSpace τ v).subtype_injective
  by_cases h : factorizableVector τ = 0
  · -- The space of the local factor is spanned by translates of `0`.
    have h0 : localFactorSpace τ v = ⊥ := by
      rw [localFactorSpace_eq_span, h, Submodule.span_eq_bot]
      simp
    exact ⟨⟨fun x y ↦ by simp [localPairing_apply, h]⟩, fun x hx ↦
      absurd (Subtype.ext ((Submodule.eq_bot_iff _).1 h0 x x.property)) hx⟩
  open scoped ComplexOrder in
  exact .smul _ (RCLike.inv_pos.2 (LinearMap.IsPosDef.apply_self_pos h))

/-- **Positive definite invariant forms on the local factors are unique up to a positive scalar**:
each of them is a positive multiple of the local pairing of a given positive definite invariant form
on `τ`. -/
theorem exists_pos_eq_smul_localPairing
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] [Module ℂ U]
    {τ : Representation ℂ (FiniteAdelicPoints R K H) U} [IsAdmissible τ] [τ.IsIrreducible]
    {B : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} [B.IsPosDef] (hB : IsInvariantSesqForm τ B) (v : HeightOneSpectrum R)
    {C : localFactorSpace τ v →ₗ⋆[ℂ] localFactorSpace τ v →ₗ[ℂ] ℂ} [C.IsPosDef]
    (hC : IsInvariantSesqForm (localFactor τ v) C) :
    ∃ c : ℝ, 0 < c ∧ C = (c : ℂ) • localPairing τ B v :=
  have := isPosDef_localPairing (τ := τ) B v
  (isInvariantSesqForm_localPairing v hB).exists_pos_eq_smul
    ((exists_openSubgroup_isCompact ℂ v).imp fun _ ↦ And.left) hC

end AdelicPoints

end TauCeti
