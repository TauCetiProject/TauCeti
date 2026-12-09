/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic

import TauCeti.NumberTheory.HeckeRing.Algebra
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Commutativity
import TauCeti.NumberTheory.Padics.Matrix
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# The rational local Hecke ring of `GL_n` as a central localization

Let `K = GL_n(ℤ_p)`. The rational local Hecke ring `H(K, GL_n(ℚ_p))` is the localization of the
integral one `H(K, M_n(ℤ_p) ∩ GL_n(ℚ_p))` away from the central coset `[K (p I) K]`, along the
inclusion `HeckeRing.GLn.padicIntegralToRationalRingHom`. The coset becomes the unit
`HeckeRing.GLn.padicScalarUnit`; a basis element `[K g K]` times `[K (p I) K]^k` is
`[K (p^k g) K]`, which is integral once `p^k g` has entries in `ℤ_p`; and the inclusion is
injective, so nothing else is inverted.

Both rings are commutative. Every double coset of `K` in `GL_n(ℚ_p)` is fixed by transposition, by
the Cartan decomposition, which makes the rational ring commutative
(`HeckeRing.GLn.mul_comm_integralGLHeckeRing`), and the integral ring embeds into it. The
commutative ring structures are definitions, to be activated as local instances.

## Main definitions

* `HeckeRing.GLn.commRingPadicRationalHeckeRing`, `HeckeRing.GLn.commRingPadicIntegralHeckeRing`:
  the two local Hecke rings as commutative rings.
* `HeckeRing.GLn.padicScalarElem`: the central coset `[K (p I) K]` in the integral local Hecke
  ring.
* `HeckeRing.GLn.padicRationalHeckeRingLift`: the extension to the rational local Hecke ring of a
  ring homomorphism out of the integral one that inverts `[K (p I) K]`.

## Main results

* `HeckeRing.GLn.mul_comm_padicRationalHeckeRing`, `HeckeRing.GLn.mul_comm_padicIntegralHeckeRing`:
  both local Hecke rings are commutative.
* `HeckeRing.GLn.val_padicScalarUnit_pow`: the powers of `[K (p I) K]` are the cosets
  `[K (p^k I) K]`.
* `HeckeRing.GLn.exists_mul_padicScalarUnit_pow_eq`: every element of the rational ring times a
  power of `[K (p I) K]` is integral.
* `HeckeRing.GLn.isLocalization_away_padicScalarElem`: the rational local Hecke ring is the
  localization of the integral one away from `[K (p I) K]`.
* `HeckeRing.GLn.padicRationalHeckeRingLift_padicIntegralToRationalRingHom`,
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

/-- The rational local Hecke ring over a commutative ring `S` as a commutative ring, extending the
ambient `Ring` instance. -/
-- `@[expose]` keeps `toRing` definitionally equal to the ambient `Ring` instance when activated
-- as a local instance in downstream modules.
@[expose, instance_reducible]
noncomputable def commRingPadicRationalHeckeRing (S : Type*) [CommRing S] :
    CommRing (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Ring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicRationalHeckeRing n p S }

/-- The integral local Hecke ring over a commutative ring `S` as a commutative ring, extending the
ambient `Ring` instance. -/
-- See `commRingPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commRingPadicIntegralHeckeRing (S : Type*) [CommRing S] :
    CommRing (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Ring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicIntegralHeckeRing n p S }

end Commutativity

section CentralCoset

/-- The central coset `[K (p I) K]` as an element of the integral local Hecke ring. -/
noncomputable def padicScalarElem : PadicIntegralHeckeRing n p :=
  HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1

/-- Defining equation for the sealed definition `padicScalarElem`. -/
theorem padicScalarElem_def :
    padicScalarElem n p = HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1 :=
  (rfl)

/-- The inclusion sends `[K (p I) K]` to the unit `padicScalarUnit` of the rational local Hecke
ring. -/
theorem padicIntegralToRationalRingHom_padicScalarElem :
    padicIntegralToRationalRingHom n p ℤ (padicScalarElem n p) = padicScalarUnit n p :=
  (val_padicScalarUnit n p).symm

/-- The `k`-th power of the central unit `[K (p I) K]` is the coset `[K (p^k I) K]`. -/
theorem val_padicScalarUnit_pow (k : ℕ) :
    ((padicScalarUnit n p ^ k : (PadicRationalHeckeRing n p)ˣ) : PadicRationalHeckeRing n p) =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨padicScalar n p ^ k, Submonoid.mem_top _⟩) 1 := by
  induction k with
  | zero =>
    rw [pow_zero, Units.val_one, HeckeCosetModule.one_def ℤ, HeckeCoset.one_def]
    exact congrArg (HeckeCosetModule.single ℤ · 1) (HeckeCoset.mk_congr_val (pow_zero _).symm)
  | succ k ih =>
    have hu : (padicScalarUnit n p : PadicRationalHeckeRing n p) =
        HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
          ⟨padicScalar n p, Submonoid.mem_top _⟩) 1 := by
      rw [val_padicScalarUnit, padicIntegralToRationalRingHom_single, HeckeCoset.map_mk]
      exact congrArg (HeckeCosetModule.single ℤ · 1)
        (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))
    rw [pow_succ, Units.val_mul, ih, hu,
      HeckeCosetModule.single_mul_single_of_mem_normalizer_right ℤ
        (center_le_normalizer _ (padicScalar_mem_center n p))]
    exact congrArg (HeckeCosetModule.single ℤ · 1) (HeckeCoset.mk_congr_val (pow_succ _ _).symm)

/-- A basis element `[K g K]` of the rational local Hecke ring times `[K (p I) K]^k` is the
integral basis element `[K (p^k g) K]`, once `g (p^k I)` has entries in `ℤ_p`. -/
private theorem single_mul_padicScalarUnit_pow (g : GL (Fin n) ℚ_[p]) (k : ℕ)
    (hg : g * padicScalar n p ^ k ∈ padicIntEntries (Fin n) p) (b : ℤ) :
    HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨g, Submonoid.mem_top _⟩) b * (padicScalarUnit n p : PadicRationalHeckeRing n p) ^ k =
      padicIntegralToRationalRingHom n p ℤ (HeckeCosetModule.single ℤ
        (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) ⟨_, hg⟩) b) := by
  rw [← Units.val_pow_eq_pow_val, val_padicScalarUnit_pow, ← HeckeCosetModule.smul_single_one,
    smul_mul_assoc,
    HeckeCosetModule.single_mul_single_of_mem_normalizer_right ℤ
      (center_le_normalizer _ (pow_mem (padicScalar_mem_center n p) k)),
    HeckeCosetModule.smul_single_one, padicIntegralToRationalRingHom_single, HeckeCoset.map_mk]
  exact congrArg (HeckeCosetModule.single ℤ · b)
    (HeckeCoset.mk_congr_val (by rw [Submonoid.coe_mul, Submonoid.coe_inclusion]))

/-- **Denominator clearing in the rational local Hecke ring**: every element times a power of the
central unit `[K (p I) K]` lies in the integral local Hecke ring. -/
theorem exists_mul_padicScalarUnit_pow_eq (z : PadicRationalHeckeRing n p) :
    ∃ (k : ℕ) (a : PadicIntegralHeckeRing n p),
      z * (padicScalarUnit n p : PadicRationalHeckeRing n p) ^ k =
        padicIntegralToRationalRingHom n p ℤ a := by
  induction z using HeckeCosetModule.induction_linear with
  | h0 => exact ⟨0, 0, by rw [zero_mul, map_zero]⟩
  | hadd z₁ z₂ h₁ h₂ =>
    obtain ⟨k₁, a₁, h₁⟩ := h₁
    obtain ⟨k₂, a₂, h₂⟩ := h₂
    refine ⟨k₁ + k₂, a₁ * padicScalarElem n p ^ k₂ + a₂ * padicScalarElem n p ^ k₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, padicIntegralToRationalRingHom_padicScalarElem,
      ← h₁, ← h₂, add_mul, pow_add, ← mul_assoc, mul_assoc z₂, ← pow_add, ← pow_add, add_comm k₂]
  | hsingle D b =>
    induction D using HeckeCoset.induction with
    | h g =>
      obtain ⟨g, -⟩ := g
      obtain ⟨k, A, hA⟩ :=
        exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix (Fin n) (Fin n) ℚ_[p])
      have hg : g * padicScalar n p ^ k ∈ padicIntEntries (Fin n) p := by
        refine mem_padicIntEntries_iff.mpr ⟨A, ?_⟩
        rw [hA, Units.val_mul, Units.val_pow_eq_pow_val, coe_padicScalar, ← map_pow,
          scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
      exact ⟨k, _, single_mul_padicScalarUnit_pow n p g k hg b⟩

end CentralCoset

section Localization

attribute [local instance] commRingPadicIntegralHeckeRing commRingPadicRationalHeckeRing

/-- **The rational local Hecke ring is the localization of the integral one away from the central
coset `[K (p I) K]`**, along the inclusion `padicIntegralToRationalRingHom`, for the commutative
ring structures `commRingPadicIntegralHeckeRing` and `commRingPadicRationalHeckeRing`. -/
theorem isLocalization_away_padicScalarElem :
    letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
    IsLocalization.Away (padicScalarElem n p) (PadicRationalHeckeRing n p) :=
  letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  IsLocalization.Away.mk _ (isUnit_padicIntegralToRationalRingHom_single_padicScalar n p)
    (fun z ↦ by
      obtain ⟨k, a, h⟩ := exists_mul_padicScalarUnit_pow_eq n p z
      exact ⟨k, a, by
        rwa [RingHom.algebraMap_toAlgebra, padicIntegralToRationalRingHom_padicScalarElem]⟩)
    (fun _ _ h ↦ ⟨0, by rw [padicIntegralToRationalRingHom_injective n p ℤ h]⟩)

variable {n p} {R : Type*} [Semiring R]

/-- **The universal property of the central localization**: a ring homomorphism `g` from the
integral local Hecke ring to a semiring `R` that sends `[K (p I) K]` to a unit extends along the
inclusion `padicIntegralToRationalRingHom` to the rational local Hecke ring, uniquely by
`padicRationalHeckeRing_ringHom_ext`. -/
noncomputable def padicRationalHeckeRingLift (g : PadicIntegralHeckeRing n p →+* R)
    (hg : IsUnit (g (padicScalarElem n p))) : PadicRationalHeckeRing n p →+* R :=
  letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p
  IsLocalization.Away.liftNoncomm (padicScalarElem n p) g hg

/-- `padicRationalHeckeRingLift` extends `g` along `padicIntegralToRationalRingHom`. -/
@[simp]
theorem padicRationalHeckeRingLift_padicIntegralToRationalRingHom
    (g : PadicIntegralHeckeRing n p →+* R) (hg : IsUnit (g (padicScalarElem n p)))
    (a : PadicIntegralHeckeRing n p) :
    padicRationalHeckeRingLift g hg (padicIntegralToRationalRingHom n p ℤ a) = g a :=
  letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p
  IsLocalization.Away.liftNoncomm_eq (padicScalarElem n p) g hg a

/-- Ring homomorphisms out of the rational local Hecke ring are determined by their restrictions
to the integral one. -/
theorem padicRationalHeckeRing_ringHom_ext {f₁ f₂ : PadicRationalHeckeRing n p →+* R}
    (h : f₁.comp (padicIntegralToRationalRingHom n p ℤ) =
      f₂.comp (padicIntegralToRationalRingHom n p ℤ)) : f₁ = f₂ :=
  letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p
  IsLocalization.ringHom_ext (Submonoid.powers (padicScalarElem n p)) h

/-- A ring homomorphism out of the rational local Hecke ring is `padicRationalHeckeRingLift g hg`
exactly when its restriction to the integral one is `g`. -/
theorem eq_padicRationalHeckeRingLift_iff (g : PadicIntegralHeckeRing n p →+* R)
    (hg : IsUnit (g (padicScalarElem n p))) (f : PadicRationalHeckeRing n p →+* R) :
    f = padicRationalHeckeRingLift g hg ↔ f.comp (padicIntegralToRationalRingHom n p ℤ) = g := by
  have hlift : (padicRationalHeckeRingLift g hg).comp (padicIntegralToRationalRingHom n p ℤ) = g :=
    RingHom.ext (padicRationalHeckeRingLift_padicIntegralToRationalRingHom g hg)
  exact ⟨fun h ↦ h ▸ hlift, fun h ↦ padicRationalHeckeRing_ringHom_ext (h.trans hlift.symm)⟩

end Localization

end HeckeRing.GLn
