/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic

import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Commutativity
import TauCeti.NumberTheory.Padics.Matrix
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# The rational local Hecke ring of `GL_n` as a central localization

Let `K = GL_n(ℤ_p)` and let `S` be a commutative coefficient semiring. The rational local Hecke
ring `H(K, GL_n(ℚ_p))` over `S` is the localization of the integral one
`H(K, M_n(ℤ_p) ∩ GL_n(ℚ_p))` away from the central coset `[K (p I) K]`
(`HeckeRing.GLn.padicScalarElem`), along the inclusion
`HeckeRing.GLn.padicIntegralToRationalRingHom`. The coset becomes the unit
`HeckeRing.GLn.padicScalarUnit`, and a basis element `[K g K]` times `[K (p I) K]^k` is
`[K (p^k g) K]`, which is integral once `p^k g` has entries in `ℤ_p`. The inclusion has zero
kernel: it identifies no two distinct integral elements, which is the equality criterion of the
localization with exponent `0`. An integral element becomes a unit in the rational ring exactly
when it divides a power of `[K (p I) K]` in the integral one, and by the universal property a ring
homomorphism out of the integral ring extends to the rational one exactly when it sends
`[K (p I) K]` to a unit.

Both rings are commutative. Every double coset of `K` in `GL_n(ℚ_p)` is fixed by transposition, by
the Cartan decomposition, which makes the rational ring commutative
(`HeckeRing.GLn.mul_comm_integralGLHeckeRing`), and the integral ring embeds into it. The
commutative structures are definitions, to be activated as local instances.

## Main definitions

* `HeckeRing.GLn.commSemiringPadicRationalHeckeRing`,
  `HeckeRing.GLn.commSemiringPadicIntegralHeckeRing`: the two local Hecke rings over a
  commutative semiring as commutative semirings; `HeckeRing.GLn.commRingPadicRationalHeckeRing`
  and `HeckeRing.GLn.commRingPadicIntegralHeckeRing` over a commutative ring as commutative rings.
* `HeckeRing.GLn.padicRationalHeckeRingLift`: the extension to the rational local Hecke ring of a
  ring homomorphism out of the integral one that inverts `[K (p I) K]`. It follows the global
  `HeckeRing.GLn.pLocalRationalSubringLift` and its extension and uniqueness API.

## Main results

* `HeckeRing.GLn.mul_comm_padicRationalHeckeRing`, `HeckeRing.GLn.mul_comm_padicIntegralHeckeRing`:
  both local Hecke rings are commutative.
* `HeckeRing.GLn.exists_mul_padicScalarUnit_pow_eq`: every element of the rational ring times a
  power of `[K (p I) K]` is integral.
* `HeckeRing.GLn.isLocalization_away_padicScalarElem`: the rational local Hecke ring is the
  localization of the integral one away from `[K (p I) K]`.
* `HeckeRing.GLn.padicRationalHeckeRingLift_padicIntegralToRationalRingHom`,
  `HeckeRing.GLn.padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom`,
  `HeckeRing.GLn.padicRationalHeckeRingLift_single_inv_padicScalar`,
  `HeckeRing.GLn.padicRationalHeckeRing_ringHom_ext`,
  `HeckeRing.GLn.eq_padicRationalHeckeRingLift_iff`: the universal property, with the integral
  ring as source and the rational ring as target, into any semiring.

## References

* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.2.
-/

public section

open Matrix Subgroup TauCeti
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

section Commutativity

/-- **The rational local Hecke ring of `GL_n` is commutative** over every commutative coefficient
semiring: the case `ℤ_p ⊂ ℚ_p` of `HeckeRing.GLn.mul_comm_integralGLHeckeRing`. -/
theorem mul_comm_padicRationalHeckeRing (S : Type*) [CommSemiring S]
    (f g : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) : f * g = g * f := by
  -- `GLPadicInt (Fin n) p` is only propositionally equal to `integralGL ℤ_[p] ℚ_[p] (Fin n)`;
  -- generalizing the subgroup lets `subst` transport the statement with its Hecke-triple instance.
  have key (H : Subgroup (GL (Fin n) ℚ_[p])) [IsHeckeTriple (⊤ : Submonoid _) H H]
      (hH : H = integralGL ℤ_[p] ℚ_[p] (Fin n))
      (f g : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) H S) : f * g = g * f := by
    subst hH
    exact mul_comm_integralGLHeckeRing ℤ_[p] ℚ_[p] n S f g
  exact key _ glPadicInt_eq_integralGL f g

/-- **The integral local Hecke ring of `GL_n` is commutative** over every commutative coefficient
semiring, since it embeds into the rational one. -/
theorem mul_comm_padicIntegralHeckeRing (S : Type*) [CommSemiring S]
    (f g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) : f * g = g * f :=
  padicIntegralToRationalRingHom_injective n p S (by
    rw [map_mul, map_mul, mul_comm_padicRationalHeckeRing])

/-- The rational local Hecke ring over a commutative semiring `S` as a commutative semiring,
extending the ambient `Semiring` instance. -/
-- `@[expose]` keeps `toSemiring` definitionally equal to the ambient `Semiring` instance when
-- activated as a local instance in downstream modules.
@[expose, instance_reducible]
noncomputable def commSemiringPadicRationalHeckeRing (S : Type*) [CommSemiring S] :
    CommSemiring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Semiring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S))
    with mul_comm := mul_comm_padicRationalHeckeRing n p S }

/-- The integral local Hecke ring over a commutative semiring `S` as a commutative semiring,
extending the ambient `Semiring` instance. -/
-- See `commSemiringPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commSemiringPadicIntegralHeckeRing (S : Type*) [CommSemiring S] :
    CommSemiring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Semiring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicIntegralHeckeRing n p S }

/-- The rational local Hecke ring over a commutative ring `S` as a commutative ring, extending the
ambient `Ring` instance. -/
-- See `commSemiringPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commRingPadicRationalHeckeRing (S : Type*) [CommRing S] :
    CommRing (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Ring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicRationalHeckeRing n p S }

/-- The integral local Hecke ring over a commutative ring `S` as a commutative ring, extending the
ambient `Ring` instance. -/
-- See `commSemiringPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commRingPadicIntegralHeckeRing (S : Type*) [CommRing S] :
    CommRing (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Ring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicIntegralHeckeRing n p S }

end Commutativity

section CentralCoset

variable (S : Type*) [Semiring S]

/-- A basis element `[K g K]` of the rational local Hecke ring times `[K (p I) K]^k` is the
integral basis element `[K (p^k g) K]`, once `g (p^k I)` has entries in `ℤ_p`. -/
private theorem single_mul_padicScalarUnit_pow (g : GL (Fin n) ℚ_[p]) (k : ℕ)
    (hg : g * padicScalar n p ^ k ∈ padicIntEntries (Fin n) p) (b : S) :
    HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨g, Submonoid.mem_top _⟩) b * (padicScalarUnit n p S :
          𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) ^ k =
      padicIntegralToRationalRingHom n p S (HeckeCosetModule.single S
        (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) ⟨_, hg⟩) b) := by
  -- The normalizer product `[K g K] [K (p^k I) K] = [K (g p^k) K]`, with coefficients `1`.
  have h := HeckeCosetModule.single_mul_single_of_mem_normalizer_right S
    (Γ := GLPadicInt (Fin n) p) (x := ⟨g, Submonoid.mem_top _⟩)
    (y := ⟨padicScalar n p ^ k, Submonoid.mem_top _⟩)
    (center_le_normalizer _ (pow_mem (padicScalar_mem_center n p) k))
  rw [HeckeCosetModule.single_mul_single, one_smul, one_smul] at h
  rw [← Units.val_pow_eq_pow_val, val_padicScalarUnit_pow, HeckeCosetModule.single_mul_single,
    one_smul, h, HeckeCosetModule.smul_single_one, padicIntegralToRationalRingHom_single_mk]
  exact congrArg (HeckeCosetModule.single S · b) (HeckeCoset.mk_congr_val (by simp))

/-- **Denominator clearing in the rational local Hecke ring**: every element times a power of the
central unit `[K (p I) K]` lies in the integral local Hecke ring. -/
theorem exists_mul_padicScalarUnit_pow_eq
    (z : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :
    ∃ (k : ℕ) (a : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S),
      z * (padicScalarUnit n p S :
          𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) ^ k =
        padicIntegralToRationalRingHom n p S a := by
  induction z using HeckeCosetModule.induction_linear with
  | h0 => exact ⟨0, 0, by rw [zero_mul, map_zero]⟩
  | hadd z₁ z₂ h₁ h₂ =>
    obtain ⟨k₁, a₁, h₁⟩ := h₁
    obtain ⟨k₂, a₂, h₂⟩ := h₂
    refine ⟨k₁ + k₂, a₁ * padicScalarElem n p S ^ k₂ + a₂ * padicScalarElem n p S ^ k₁, ?_⟩
    -- Map the numerator and use the induction hypotheses; then only powers of the unit move.
    simp only [map_add, map_mul, map_pow, ← val_padicScalarUnit, ← h₁, ← h₂]
    simp only [add_mul, mul_assoc, ← pow_add, add_comm k₂ k₁]
  | hsingle D b =>
    induction D using HeckeCoset.induction with
    | h g =>
      obtain ⟨g, -⟩ := g
      obtain ⟨k, A, hA⟩ :=
        exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix (Fin n) (Fin n) ℚ_[p])
      exact ⟨k, _, single_mul_padicScalarUnit_pow n p S g k
        (mem_padicIntEntries_iff.mpr ⟨A, hA.trans (coe_mul_padicScalar_pow n p g k).symm⟩) b⟩

end CentralCoset

section Localization

variable (S : Type*) [CommSemiring S]

attribute [local instance] commSemiringPadicIntegralHeckeRing commSemiringPadicRationalHeckeRing

/-- **The rational local Hecke ring is the localization of the integral one away from the central
coset `[K (p I) K]`**, along the inclusion `padicIntegralToRationalRingHom`, over every commutative
coefficient semiring `S`, for the commutative structures `commSemiringPadicIntegralHeckeRing` and
`commSemiringPadicRationalHeckeRing`. -/
theorem isLocalization_away_padicScalarElem :
    letI := (padicIntegralToRationalRingHom n p S).toAlgebra
    IsLocalization.Away (padicScalarElem n p S)
      (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  IsLocalization.Away.mk _ (isUnit_padicIntegralToRationalRingHom_padicScalarElem n p S)
    (fun z ↦ by
      obtain ⟨k, a, h⟩ := exists_mul_padicScalarUnit_pow_eq n p S z
      exact ⟨k, a, by rwa [RingHom.algebraMap_toAlgebra, ← val_padicScalarUnit]⟩)
    (fun _ _ h ↦ ⟨0, by rw [padicIntegralToRationalRingHom_injective n p S h]⟩)

variable {n p S} {R : Type*} [Semiring R]

/-- **The universal property of the central localization**: a ring homomorphism `g` from the
integral local Hecke ring to a semiring `R` that sends `[K (p I) K]` to a unit extends along the
inclusion `padicIntegralToRationalRingHom` to the rational local Hecke ring, uniquely by
`padicRationalHeckeRing_ringHom_ext`. This is the local counterpart of the global
`HeckeRing.GLn.pLocalRationalSubringLift`, whose extension and uniqueness API it follows. -/
noncomputable def padicRationalHeckeRingLift
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S))) :
    𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S →+* R :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.Away.liftNoncomm (padicScalarElem n p S) g hg

/-- `padicRationalHeckeRingLift` extends `g` along `padicIntegralToRationalRingHom`. -/
@[simp]
theorem padicRationalHeckeRingLift_padicIntegralToRationalRingHom
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S)))
    (a : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :
    padicRationalHeckeRingLift g hg (padicIntegralToRationalRingHom n p S a) = g a :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.Away.liftNoncomm_eq (padicScalarElem n p S) g hg a

/-- Precomposing `padicRationalHeckeRingLift g hg` with `padicIntegralToRationalRingHom` gives
`g`. -/
@[simp]
theorem padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S))) :
    (padicRationalHeckeRingLift g hg).comp (padicIntegralToRationalRingHom n p S) = g :=
  RingHom.ext (padicRationalHeckeRingLift_padicIntegralToRationalRingHom g hg)

/-- `padicRationalHeckeRingLift g hg` sends `[K (p⁻¹ I) K]`, the inverse of the central unit
`padicScalarUnit`, to the inverse of `g [K (p I) K]`. The left-hand side is stated with the basis
element, the simp normal form of `↑(padicScalarUnit n p S)⁻¹` (`val_inv_padicScalarUnit`). -/
@[simp]
theorem padicRationalHeckeRingLift_single_inv_padicScalar
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S))) :
    padicRationalHeckeRingLift g hg (HeckeCosetModule.single S (HeckeCoset.mk
        (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩)
        1) = ↑hg.unit⁻¹ := by
  rw [← val_inv_padicScalarUnit]
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [IsUnit.unit_spec, ← padicRationalHeckeRingLift_padicIntegralToRationalRingHom g hg,
    ← val_padicScalarUnit, ← map_mul, Units.mul_inv, map_one]

/-- Ring homomorphisms out of the rational local Hecke ring are determined by their restrictions
to the integral one. -/
theorem padicRationalHeckeRing_ringHom_ext
    {f₁ f₂ : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S →+* R}
    (h : f₁.comp (padicIntegralToRationalRingHom n p S) =
      f₂.comp (padicIntegralToRationalRingHom n p S)) : f₁ = f₂ :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.ringHom_ext (Submonoid.powers (padicScalarElem n p S)) h

/-- A ring homomorphism out of the rational local Hecke ring is `padicRationalHeckeRingLift g hg`
exactly when its restriction to the integral one is `g`. -/
theorem eq_padicRationalHeckeRingLift_iff
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S)))
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S →+* R) :
    f = padicRationalHeckeRingLift g hg ↔ f.comp (padicIntegralToRationalRingHom n p S) = g :=
  ⟨fun h ↦ h ▸ padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom g hg,
    fun h ↦ padicRationalHeckeRing_ringHom_ext
      (h.trans (padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom g hg).symm)⟩

end Localization

end HeckeRing.GLn
