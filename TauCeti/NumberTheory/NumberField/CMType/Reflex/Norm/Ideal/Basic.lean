/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# The reflex norm on fractional ideals

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field `E*`. The reflex norm on finite ideles `N_{k,Φ} : 𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ`
(`TauCeti.CMType.finiteIdelicReflexNorm`) maps everywhere-integral units to everywhere-integral
units. The group of invertible fractional ideals of a number field is the quotient of its finite
ideles by the everywhere-integral units, so the reflex norm induces a homomorphism from the
fractional ideals of `k` to those of `E` (Milne, *Complex Multiplication*, §1, p.16). This is the
form of the reflex norm in the Shimura–Taniyama formula for the prime ideal factorization of the
Frobenius endomorphism of an abelian variety with complex multiplication.

On the principal ideal of `a ∈ kˣ` it is the principal ideal of the reflex norm `N_{k,Φ}(a)`.
Since the class group of `k` is finite and the group of fractional ideals of `E` is torsion-free,
this determines it (`TauCeti.CMType.eq_idealReflexNorm`), so identities between reflex norms of
elements imply the same identities for ideals.

## Main definitions

* `TauCeti.CMType.idealReflexNorm Φ hk`: the reflex norm from the invertible fractional ideals of
  `k` to those of `E`.

## Main results

* `TauCeti.CMType.idealReflexNorm_toFractionalIdeal`: the reflex norm of the fractional ideal of a
  finite idele is the fractional ideal of its reflex norm.
* `TauCeti.CMType.idealReflexNorm_toPrincipalIdeal`: `N_{k,Φ}((a)) = (N_{k,Φ}(a))`.
* `TauCeti.CMType.eq_idealReflexNorm`: `N_{k,Φ}` is the only homomorphism with this property.
* `TauCeti.CMType.idealReflexNorm_apply_eq_idealReflexNorm_relNorm`: `N_{k,Φ} = N_Φ ∘ Nm_{k/E*}`
  on fractional ideals (Milne, *Complex Multiplication*, Proposition 1.23).
* `TauCeti.CMType.idealReflexNorm_apply_of_coe_eq_singleton`: for a one-element type `Φ = {φ}`,
  the reflex norm `N_Φ` inverts the transport of fractional ideals along `φ : E ≃ E*`.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16, Proposition 1.23, p.16, and Remark 1.25, p.17.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped nonZeroDivisors

namespace TauCeti

namespace CMType

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on fractional ideals** of a CM type `Φ` on `E`, for a number field `k ⊆ ℂ`
containing the reflex field: the homomorphism from the invertible fractional ideals of `k` to
those of `E` induced by the reflex norm on finite ideles
(`TauCeti.CMType.idealReflexNorm_toFractionalIdeal`). -/
def idealReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (FractionalIdeal (𝓞 k)⁰ k)ˣ →* (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
  toFractionalIdeal.liftOfSurjective toFractionalIdeal_surjective
    ⟨toFractionalIdeal.comp (Φ.finiteIdelicReflexNorm hk), by
      rw [← MonoidHom.comap_ker, ker_toFractionalIdeal, ker_toFractionalIdeal]
      exact fun _ ha ↦ Φ.finiteIdelicReflexNorm_mem_integralUnits hk ha⟩

/-- **The reflex norm on fractional ideals is induced by the reflex norm on finite ideles**: the
reflex norm of the fractional ideal of a finite idele `a` is the fractional ideal of
`N_{k,Φ}(a)`. -/
@[simp]
theorem idealReflexNorm_toFractionalIdeal (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    Φ.idealReflexNorm hk (toFractionalIdeal a) =
      toFractionalIdeal (Φ.finiteIdelicReflexNorm hk a) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a

/-- **The reflex norm of a principal ideal**: `N_{k,Φ}((a)) = (N_{k,Φ}(a))` for `a ∈ kˣ`. -/
@[simp]
theorem idealReflexNorm_toPrincipalIdeal (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    Φ.idealReflexNorm hk (toPrincipalIdeal (𝓞 k) k a) =
      toPrincipalIdeal (𝓞 E) E (Units.map (Φ.reflexNorm hk) a) := by
  rw [← toFractionalIdeal_unitEmbedding, idealReflexNorm_toFractionalIdeal,
    finiteIdelicReflexNorm_unitEmbedding, toFractionalIdeal_unitEmbedding]

/-- **The reflex norm on fractional ideals is determined by the reflex norm of elements**: it is
the only homomorphism that sends the principal ideal `(a)` to `(N_{k,Φ}(a))` for every
`a ∈ kˣ`. -/
theorem eq_idealReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {f : (FractionalIdeal (𝓞 k)⁰ k)ˣ →* (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hf : ∀ a : kˣ, f (toPrincipalIdeal (𝓞 k) k a) =
      toPrincipalIdeal (𝓞 E) E (Units.map (Φ.reflexNorm hk) a)) :
    f = Φ.idealReflexNorm hk :=
  FractionalIdeal.units_hom_ext_toPrincipalIdeal isMulTorsion_of_finite fun a ↦ by
    rw [hf, idealReflexNorm_toPrincipalIdeal]

/-- **The reflex norm on fractional ideals through the norm to the reflex field**:
`N_{k,Φ}(I) = N_Φ(Nm_{k/E*}(I))` for a number field `k ⊆ ℂ` containing the reflex field `E*`,
where `N_Φ = N_{E*,Φ}`. -/
theorem idealReflexNorm_apply_eq_idealReflexNorm_relNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    letI := (IntermediateField.inclusion hk).toRingHom.toAlgebra
    Φ.idealReflexNorm hk I =
      Φ.idealReflexNorm le_rfl (FractionalIdeal.relNorm (𝓞 Φ.reflexField) Φ.reflexField I) := by
  let := (IntermediateField.inclusion hk).toRingHom.toAlgebra
  have h : (Φ.idealReflexNorm le_rfl).comp
      (FractionalIdeal.relNorm (𝓞 Φ.reflexField) Φ.reflexField) = Φ.idealReflexNorm hk :=
    Φ.eq_idealReflexNorm hk fun a ↦ by
      rw [MonoidHom.comp_apply, FractionalIdeal.relNorm_toPrincipalIdeal,
        idealReflexNorm_toPrincipalIdeal]
      refine congrArg _ (Units.ext ?_)
      simp only [Units.coe_map, reflexNorm_apply_eq_reflexNorm_norm Φ hk]
  exact (DFunLike.congr_fun h I).symm

/-- **The reflex norm on fractional ideals of a one-element CM type.** If `Φ = {φ}`, as for an
imaginary quadratic field, then `φ` is an isomorphism `e` of `E` with its reflex field, and `N_Φ`
inverts the transport of fractional ideals along `e`. -/
theorem idealReflexNorm_apply_of_coe_eq_singleton {Φ : CMType E} {φ : E →+* ℂ}
    (hΦ : (Φ : Set (E →+* ℂ)) = {φ}) (e : E ≃+* Φ.reflexField) (he : ∀ c, (e c : ℂ) = φ c)
    (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    Φ.idealReflexNorm le_rfl
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv E Φ.reflexField
          (RingOfIntegers.mapRingEquiv e)).toMulEquiv J) = J := by
  have h : (Φ.idealReflexNorm le_rfl).comp
      (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv E Φ.reflexField
        (RingOfIntegers.mapRingEquiv e)).toMulEquiv).toMonoidHom = MonoidHom.id _ :=
    FractionalIdeal.units_hom_ext_toPrincipalIdeal isMulTorsion_of_finite fun a ↦ by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        FractionalIdeal.ringEquivOfRingEquiv_toPrincipalIdeal,
        RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv, idealReflexNorm_toPrincipalIdeal,
        MonoidHom.id_apply]
      exact congrArg _ (Units.ext (by simpa using reflexNorm_apply_of_coe_eq_singleton hΦ (he a)))
  exact DFunLike.congr_fun h J

end CMType

end TauCeti
