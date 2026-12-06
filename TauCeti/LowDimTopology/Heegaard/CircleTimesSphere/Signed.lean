/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
public import TauCeti.LowDimTopology.Heegaard.CoherentSigns
public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence

/-!
# The integral hat homology of `S¹ × S²` and its two orientation systems

The genus-one Heegaard diagram `TauCeti.HeegaardRegionSystem.circleTimesSphere 0` of `S¹ × S²`,
with its basepoint in the annulus, has two generators `p₀` and `p₁`, and the hat differential
counts the two bigons `B₁` and `B₂` from `p₀` to `p₁` and nothing else. Modulo two they cancel,
and the hat complex is `𝔽₂²` with zero differential
(`TauCeti.HeegaardRegionSystem.hatDifferential_circleTimesSphere_zero`). This file computes the
integral hat complex, whose differential counts the bigons with signs.

For signs `ε(x, y, D) ∈ ℤˣ` on domains, standing for the signs of the counted disks in an
orientation system, the signed hat differential is

`∂ p₀ = (ε(B₁) + ε(B₂)) p₁`, `∂ p₁ = 0`

(`signedHatDifferential_circleTimesSphere_zero`), where `ε(Bᵢ)` is the sign of `Bᵢ` from `p₀`
to `p₁`. It squares to zero for every `ε`. So everything depends on whether the two bigons carry
opposite signs:

* if `ε(B₁) = -ε(B₂)`, the differential vanishes and the integral hat homology is `ℤ²`, the
  classes of `p₀` and `p₁` (`circleTimesSphereSignedHatHomologyEquivProd`);
* if `ε(B₁) = ε(B₂)`, then `∂ p₀ = ±2 p₁`, the cycles are the multiples of `p₁`, and the integral
  hat homology is `ℤ / 2`, the class of `p₁`
  (`circleTimesSphereSignedHatHomologyEquivZMod`).

**Orientation systems.** Changing the orientation system multiplies `ε` by a coherent sign system
`s` (`TauCeti.HeegaardRegionSystem.CoherentSigns`), and up to changes of the orientations of the
generators these are classified by their characters on the periodic domains
(`TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryEquiv`). Here the periodic
domains are the multiples of `P = B₁ - B₂`, so there are two classes, distinguished by the sign
`s(P) = ±1`; this is `2^{b₁(S¹ × S²)} = 2`. As `B₁ = P + B₂`, coherence gives
`s(B₁) = s(P) s(B₂)` (`CoherentSigns.sign_circleTimesSphere_single_one`), so the bigons carry
opposite signs for `ε s` exactly when `s(P) = -ε(B₁) ε(B₂)`
(`signedHatDifferential_mul_circleTimesSphere_zero_eq_zero_iff`). Both values occur
(`exists_character_circleTimesSphere_eq`). Hence, whatever the reference signs `ε`, some coherent
sign system gives the integral hat homology `ℤ²` and another gives `ℤ / 2`
(`exists_nonempty_signedHatHomology_mul_circleTimesSphere_equiv`); by the criterion above, which
of the two occurs depends only on the class of the sign system. Unlike its reduction modulo two,
the integral hat homology depends on the orientation system. As for the signed hat
differential in general, domains are counted in place of holomorphic disks, and the signs are not
derived from orientations of moduli spaces.

## Main results

* `TauCeti.HeegaardRegionSystem.signedHatDifferential_circleTimesSphere_zero`: the signed hat
  differential sends `c` to `c(p₀) (ε(B₁) + ε(B₂)) p₁`.
* `TauCeti.HeegaardRegionSystem.signedHatDifferential_circleTimesSphere_zero_eq_zero_iff`: it
  vanishes exactly when the two bigons carry opposite signs.
* `TauCeti.HeegaardRegionSystem.circleTimesSphereSignedHatHomologyEquivProd` and
  `TauCeti.HeegaardRegionSystem.circleTimesSphereSignedHatHomologyEquivZMod`: the integral hat
  homology is `ℤ²` for opposite signs and `ℤ / 2` for equal signs.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.sign_circleTimesSphere_single_one`: a coherent sign
  system gives `B₁` the sign of `B₂` times its character at `P = B₁ - B₂`.
* `TauCeti.HeegaardRegionSystem.mul_sign_circleTimesSphere_single_one_eq_mul_iff`: the bigon signs
  of `ε s` satisfy `(ε s)(B₁) = u (ε s)(B₂)` exactly when `s(P) = u ε(B₁) ε(B₂)`.
* `TauCeti.HeegaardRegionSystem.signedHatDifferential_mul_circleTimesSphere_zero_eq_zero_iff`: the
  signed hat differential of `ε s` vanishes exactly when `s(P) = -ε(B₁) ε(B₂)`.
* `TauCeti.HeegaardRegionSystem.exists_nonempty_signedHatHomology_mul_circleTimesSphere_equiv`:
  some coherent sign system gives the integral hat homology `ℤ²` and another gives `ℤ / 2`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems
  and their equivalence classes).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable (ε : (circleTimesSphere 0).Generator → (circleTimesSphere 0).Generator → (Fin 3 → ℤ) → ℤˣ)

/-- With the basepoint in the annulus, the signed hat coefficient from `p₀` to `p₁` of the
genus-one diagram of `S¹ × S²` is the sum of the signs of the two bigons. -/
theorem signedHatCoefficient_circleTimesSphere_zero_zero_one :
    (circleTimesSphere 0).signedHatCoefficient ε ![0, 1, 1] (circleTimesSphereGenerator 0 0)
        (circleTimesSphereGenerator 0 1) =
      (ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) : ℤ) +
        ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1) :=
  signedHatCoefficient_of_hatDomains_eq_pair hatDomains_circleTimesSphere_zero_zero_one
    (by simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply])

/-- The signed hat coefficients of the genus-one diagram of `S¹ × S²`: the sum of the signs of the
two bigons from `p₀` to `p₁`, and `0` otherwise. -/
theorem signedHatCoefficient_circleTimesSphere_zero (a b : Fin 2) :
    (circleTimesSphere 0).signedHatCoefficient ε ![0, 1, 1] (circleTimesSphereGenerator 0 a)
        (circleTimesSphereGenerator 0 b) =
      if a = 0 ∧ b = 1 then
        (ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) : ℤ) +
          ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)
      else 0 := by
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, and_true,
    ite_true, one_ne_zero, zero_ne_one, and_false, ite_false]
  · exact weaklyAdmissible_circleTimesSphere_zero.signedHatCoefficient_self _ _ _
  · exact signedHatCoefficient_circleTimesSphere_zero_zero_one ε
  · exact signedHatCoefficient_eq_zero_of_hatDomains_eq_empty
      hatDomains_circleTimesSphere_zero_one_zero
  · exact weaklyAdmissible_circleTimesSphere_zero.signedHatCoefficient_self _ _ _

/-- The signed hat differential of the genus-one diagram of `S¹ × S²` sends a chain `c` to
`c(p₀) (ε(B₁) + ε(B₂)) p₁`, where `ε(Bᵢ)` is the sign of the bigon `Bᵢ` from `p₀` to `p₁`. -/
theorem signedHatDifferential_circleTimesSphere_zero (c : (circleTimesSphere 0).Generator →₀ ℤ) :
    (circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1] c =
      Finsupp.single (circleTimesSphereGenerator 0 1)
        (c (circleTimesSphereGenerator 0 0) *
          ((ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
            (Pi.single 1 1) : ℤ) +
            ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
              (Pi.single 2 1))) := by
  refine Finsupp.ext fun y => ?_
  rw [← circleTimesSphereGenerator_snd_zero 0 y, signedHatDifferential_apply,
    Finsupp.sum_fintype _ _ (by simp),
    ← Fintype.sum_bijective _ (circleTimesSphereGenerator_bijective 0) _ _ fun _ => rfl,
    Fin.sum_univ_two]
  generalize (y.2 0 : Fin 2) = b
  fin_cases b <;> simp [signedHatCoefficient_circleTimesSphere_zero,
    (circleTimesSphereGenerator_bijective 0).1.eq_iff]

/-- The signed hat differential of the genus-one diagram of `S¹ × S²` squares to zero, whatever
the signs. -/
theorem signedHatDifferential_circleTimesSphere_zero_comp_self :
    (circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1] ∘ₗ
      (circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1] = 0 := by
  refine LinearMap.ext fun c => ?_
  have h := (circleTimesSphereGenerator_zero_ne_one 0).symm
  simp [signedHatDifferential_circleTimesSphere_zero, h]

/-- The signed hat differential of the genus-one diagram of `S¹ × S²` vanishes exactly when the two
bigons from `p₀` to `p₁` carry opposite signs. -/
theorem signedHatDifferential_circleTimesSphere_zero_eq_zero_iff :
    (circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1] = 0 ↔
      ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
        -ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1) := by
  rw [Units.ext_iff, Units.val_neg, ← add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    simpa [signedHatDifferential_circleTimesSphere_zero] using
      congr($h (Finsupp.single (circleTimesSphereGenerator 0 0) 1)
        (circleTimesSphereGenerator 0 1))
  · intro h
    exact LinearMap.ext fun c => by simp [signedHatDifferential_circleTimesSphere_zero, h]

/-- The signed hat complex of the genus-one diagram of `S¹ × S²` is the cone of multiplication by
`ε(B₁) + ε(B₂)` on `ℤ`. -/
private theorem circleTimesSphereChainEquiv_comp_signedHatDifferential :
    (circleTimesSphereChainEquiv 0 ℤ ℤ).toLinearMap ∘ₗ
        (circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1] =
      LinearMap.mappingCone 0 0 (DistribSMul.toLinearMap ℤ ℤ
          ((ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
            (Pi.single 1 1) : ℤ) +
            ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
              (Pi.single 2 1))) ∘ₗ
        (circleTimesSphereChainEquiv 0 ℤ ℤ).toLinearMap := by
  have h := (circleTimesSphereGenerator_zero_ne_one 0).symm
  refine LinearMap.ext fun c => ?_
  simp [signedHatDifferential_circleTimesSphere_zero, h, mul_comm]

/-- The integral hat homology of the genus-one diagram of `S¹ × S²` is the homology of the cone of
multiplication by `ε(B₁) + ε(B₂)` on `ℤ`: its kernel times its cokernel. -/
private noncomputable def circleTimesSphereSignedHatHomologyEquivCone :
    (circleTimesSphere 0).signedHatHomology ε ![0, 1, 1]
        (signedHatDifferential_circleTimesSphere_zero_comp_self ε) ≃ₗ[ℤ]
      LinearMap.ker (DistribSMul.toLinearMap ℤ ℤ
          ((ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
            (Pi.single 1 1) : ℤ) +
            ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
              (Pi.single 2 1))) ×
        (ℤ ⧸ LinearMap.range (DistribSMul.toLinearMap ℤ ℤ
          ((ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
            (Pi.single 1 1) : ℤ) +
            ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
              (Pi.single 2 1)))) :=
  (circleTimesSphereChainEquiv 0 ℤ ℤ).homologyEquiv _
      (LinearMap.mappingCone_zero_zero_comp_self _)
      (circleTimesSphereChainEquiv_comp_signedHatDifferential ε) ≪≫ₗ
    LinearMap.mappingConeZeroZeroHomologyEquiv _

/-- **The integral hat homology of `S¹ × S²` for opposite signs.** If the two bigons of the
genus-one diagram of `S¹ × S²` carry opposite signs, the signed hat differential vanishes and the
integral hat homology is `ℤ²`: the class of a cycle `c` goes to `(c(p₀), c(p₁))`
(`circleTimesSphereSignedHatHomologyEquivProd_mk`). -/
noncomputable def circleTimesSphereSignedHatHomologyEquivProd
    (h : ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      -ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)) :
    (circleTimesSphere 0).signedHatHomology ε ![0, 1, 1]
        (signedHatDifferential_circleTimesSphere_zero_comp_self ε) ≃ₗ[ℤ] ℤ × ℤ :=
  have hf : DistribSMul.toLinearMap ℤ ℤ
      ((ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
        (Pi.single 1 1) : ℤ) +
        ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)) =
      0 := LinearMap.ext fun m => by simp [h]
  circleTimesSphereSignedHatHomologyEquivCone ε ≪≫ₗ
    LinearEquiv.prodCongr
      (LinearEquiv.ofEq _ ⊤ (by rw [hf, LinearMap.ker_zero]) ≪≫ₗ Submodule.topEquiv)
      (Submodule.quotEquivOfEqBot _ (by rw [hf, LinearMap.range_zero]))

/-- For opposite signs, the class of a cycle `c` of the signed hat complex of `S¹ × S²` goes to
`(c(p₀), c(p₁))`. -/
@[simp]
theorem circleTimesSphereSignedHatHomologyEquivProd_mk
    (h : ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      -ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1))
    (c : LinearMap.ker ((circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1])) :
    circleTimesSphereSignedHatHomologyEquivProd ε h (Submodule.Quotient.mk c) =
      ((c : (circleTimesSphere 0).Generator →₀ ℤ) (circleTimesSphereGenerator 0 0),
        (c : (circleTimesSphere 0).Generator →₀ ℤ) (circleTimesSphereGenerator 0 1)) := by
  simp only [circleTimesSphereSignedHatHomologyEquivProd,
    circleTimesSphereSignedHatHomologyEquivCone, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.mappingConeZeroZeroHomologyEquiv_mk,
    LinearEquiv.prodCongr_apply, circleTimesSphereChainEquiv_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.topEquiv_apply]
  exact Prod.ext rfl (Submodule.quotEquivOfEqBot_apply_mk _ _ _)

/-- If the two bigons of the genus-one diagram of `S¹ × S²` carry the same sign, then
`ε(B₁) + ε(B₂) = 2 ε(B₂)`. -/
private theorem add_eq_two_mul_circleTimesSphere_of_eq
    (h : ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)) :
    (ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) : ℤ) +
        ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1) =
      2 * ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1) := by
  rw [h, two_mul]

/-- If the two bigons of the genus-one diagram of `S¹ × S²` carry the same sign, the multiples of
`ε(B₁) + ε(B₂) = 2 ε(B₂)` are the even integers, as `ε(B₂)` is a unit. -/
private theorem range_toLinearMap_circleTimesSphere_of_eq
    (h : ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)) :
    LinearMap.range (DistribSMul.toLinearMap ℤ ℤ
        ((ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
          (Pi.single 1 1) : ℤ) +
          ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1))) =
      Ideal.span {((2 : ℕ) : ℤ)} := by
  rw [Nat.cast_ofNat, ← Ideal.span_singleton_mul_right_unit (Units.isUnit
    (ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1))),
    ← add_eq_two_mul_circleTimesSphere_of_eq ε h]
  ext a
  simp [Ideal.mem_span_singleton', mul_comm]

/-- **The integral hat homology of `S¹ × S²` for equal signs.** If the two bigons of the genus-one
diagram of `S¹ × S²` carry the same sign, then `∂ p₀ = ±2 p₁`, and the integral hat homology is
`ℤ / 2`: the class of a cycle `c` goes to `c(p₁)` modulo two
(`circleTimesSphereSignedHatHomologyEquivZMod_mk`). -/
noncomputable def circleTimesSphereSignedHatHomologyEquivZMod
    (h : ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)) :
    (circleTimesSphere 0).signedHatHomology ε ![0, 1, 1]
        (signedHatDifferential_circleTimesSphere_zero_comp_self ε) ≃ₗ[ℤ] ZMod 2 :=
  circleTimesSphereSignedHatHomologyEquivCone ε ≪≫ₗ
    LinearEquiv.prodCongr
      (LinearEquiv.ofEq _ ⊥ (LinearMap.ker_eq_bot.mpr <| smul_right_injective ℤ <| by
        rw [add_eq_two_mul_circleTimesSphere_of_eq ε h]
        exact mul_ne_zero two_ne_zero (Units.ne_zero _)))
      (Submodule.quotEquivOfEq _ _ (range_toLinearMap_circleTimesSphere_of_eq ε h) ≪≫ₗ
        (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv) ≪≫ₗ
    LinearEquiv.uniqueProd

/-- For equal signs, the class of a cycle `c` of the signed hat complex of `S¹ × S²` goes to
`c(p₁)` modulo two. -/
@[simp]
theorem circleTimesSphereSignedHatHomologyEquivZMod_mk
    (h : ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1))
    (c : LinearMap.ker ((circleTimesSphere 0).signedHatDifferential ε ![0, 1, 1])) :
    circleTimesSphereSignedHatHomologyEquivZMod ε h (Submodule.Quotient.mk c) =
      ((c : (circleTimesSphere 0).Generator →₀ ℤ) (circleTimesSphereGenerator 0 1) : ZMod 2) := by
  simp only [circleTimesSphereSignedHatHomologyEquivZMod,
    circleTimesSphereSignedHatHomologyEquivCone, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.mappingConeZeroZeroHomologyEquiv_mk,
    LinearEquiv.prodCongr_apply, LinearEquiv.uniqueProd_apply, circleTimesSphereChainEquiv_apply,
    Submodule.quotEquivOfEq_mk, AddEquiv.coe_toIntLinearEquiv, RingEquiv.toAddEquiv_eq_coe,
    RingEquiv.coe_toAddEquiv]
  rw [Ideal.Quotient.mk_eq_mk, ← RingEquiv.coe_toRingHom, ← RingHom.comp_apply,
    Int.quotientSpanNatEquivZMod_comp_Quotient_mk, eq_intCast]

/-! ### Orientation systems -/

/-- A coherent sign system on the genus-one diagram of `S¹ × S²` gives the bigon `B₁` the sign of
the bigon `B₂` times its character at the periodic domain `P = B₁ - B₂`, since `B₁ = P + B₂`. -/
theorem CoherentSigns.sign_circleTimesSphere_single_one (s : (circleTimesSphere 0).CoherentSigns) :
    s.sign (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) =
      CoherentSigns.character (circleTimesSphereGenerator 0 0) s circleTimesSpherePeriodicDomain *
        s.sign (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
          (Pi.single 2 1) := by
  have h := s.sign_add
    (isDomainBetween_of_mem_periodicDomains circleTimesSpherePeriodicDomain.property
      (circleTimesSphereGenerator 0 0))
    (basepoint_eq_zero_of_mem_periodicDomains circleTimesSpherePeriodicDomain.property)
    (isDomainBetween_circleTimesSphere_single_two 0) (fun _ => by simp)
  rw [CoherentSigns.character_apply, ← h, coe_circleTimesSpherePeriodicDomain, sub_add_cancel]

/-- For a coherent sign system `s` on the genus-one diagram of `S¹ × S²`, the signs of the
bigons for `ε s` satisfy `(ε s)(B₁) = u (ε s)(B₂)` exactly when the character of `s` at the
periodic domain `P = B₁ - B₂` is `u ε(B₁) ε(B₂)`: by coherence `s(B₁) = s(P) s(B₂)`, and every
unit of `ℤ` is its own inverse. -/
theorem mul_sign_circleTimesSphere_single_one_eq_mul_iff (s : (circleTimesSphere 0).CoherentSigns)
    (u : ℤˣ) :
    (ε * s.sign) (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
        (Pi.single 1 1) =
      u * (ε * s.sign) (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
        (Pi.single 2 1) ↔
      CoherentSigns.character (circleTimesSphereGenerator 0 0) s circleTimesSpherePeriodicDomain =
        u * ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) *
          ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
            (Pi.single 2 1) := by
  simp only [Pi.mul_apply, CoherentSigns.sign_circleTimesSphere_single_one]
  generalize CoherentSigns.character (circleTimesSphereGenerator 0 0) s
      circleTimesSpherePeriodicDomain = c,
    ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) = a,
    ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1) = b,
    s.sign (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1) = t
  calc a * (c * t) = u * (b * t) ↔ a * c = u * b := by rw [← mul_assoc, ← mul_assoc, mul_left_inj]
    _ ↔ a * c = a * (u * a * b) := by
      rw [mul_assoc u, mul_left_comm a u, ← mul_assoc a a, Int.units_mul_self, one_mul]
    _ ↔ c = u * a * b := mul_right_inj a

/-- **The signs of the bigons under a change of orientation system.** For a coherent sign system
`s` on the genus-one diagram of `S¹ × S²`, the signed hat differential of `ε s` vanishes exactly
when the character of `s` at the periodic domain `P = B₁ - B₂` is `-ε(B₁) ε(B₂)`. -/
theorem signedHatDifferential_mul_circleTimesSphere_zero_eq_zero_iff
    (s : (circleTimesSphere 0).CoherentSigns) :
    (circleTimesSphere 0).signedHatDifferential (ε * s.sign) ![0, 1, 1] = 0 ↔
      CoherentSigns.character (circleTimesSphereGenerator 0 0) s circleTimesSpherePeriodicDomain =
        -(ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) *
          ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1)
            (Pi.single 2 1)) := by
  rw [signedHatDifferential_circleTimesSphere_zero_eq_zero_iff, ← neg_one_mul,
    mul_sign_circleTimesSphere_single_one_eq_mul_iff, mul_assoc, neg_one_mul]

/-- Every sign is the value at the periodic domain `B₁ - B₂` of the character of a coherent sign
system on the genus-one diagram of `S¹ × S²`: the two classes of coherent sign systems both
occur. -/
theorem exists_character_circleTimesSphere_eq (u : ℤˣ) :
    ∃ s : (circleTimesSphere 0).CoherentSigns,
      CoherentSigns.character (circleTimesSphereGenerator 0 0) s circleTimesSpherePeriodicDomain =
        u := by
  -- The character `P ↦ u ^ P(B₁)`: the periodic domains are the multiples of `B₁ - B₂`.
  let ψ : AddChar (circleTimesSphere 0).periodicDomains ℤˣ :=
    { toFun P := u ^ (P : Fin 3 → ℤ) 1
      map_zero_eq_one' := by simp
      map_add_eq_mul' P Q := by simp [zpow_add] }
  obtain ⟨s, hs⟩ := CoherentSigns.character_surjective (circleTimesSphereGenerator 0 0) ψ
  exact ⟨s, by simp [hs, ψ]⟩

/-- **The integral hat homology of `S¹ × S²` depends on the orientation system.** For every choice
of reference signs `ε`, multiplying them by some coherent sign system gives the integral hat
homology `ℤ²`, and by another gives `ℤ / 2`. Which of the two a sign system gives depends only on
its character at `B₁ - B₂`, by
`signedHatDifferential_mul_circleTimesSphere_zero_eq_zero_iff`. -/
theorem exists_nonempty_signedHatHomology_mul_circleTimesSphere_equiv :
    (∃ s : (circleTimesSphere 0).CoherentSigns,
      Nonempty ((circleTimesSphere 0).signedHatHomology (ε * s.sign) ![0, 1, 1]
        (signedHatDifferential_circleTimesSphere_zero_comp_self _) ≃ₗ[ℤ] ℤ × ℤ)) ∧
    ∃ s : (circleTimesSphere 0).CoherentSigns,
      Nonempty ((circleTimesSphere 0).signedHatHomology (ε * s.sign) ![0, 1, 1]
        (signedHatDifferential_circleTimesSphere_zero_comp_self _) ≃ₗ[ℤ] ZMod 2) := by
  constructor
  · obtain ⟨s, hs⟩ := exists_character_circleTimesSphere_eq
      (-(ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) *
        ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1)))
    exact ⟨s, ⟨circleTimesSphereSignedHatHomologyEquivProd _
      ((signedHatDifferential_circleTimesSphere_zero_eq_zero_iff _).mp
        ((signedHatDifferential_mul_circleTimesSphere_zero_eq_zero_iff ε s).mpr hs))⟩⟩
  · obtain ⟨s, hs⟩ := exists_character_circleTimesSphere_eq
      (ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 1 1) *
        ε (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) (Pi.single 2 1))
    refine ⟨s, ⟨circleTimesSphereSignedHatHomologyEquivZMod _ ?_⟩⟩
    simpa using (mul_sign_circleTimesSphere_single_one_eq_mul_iff ε s 1).mpr (by rw [hs, one_mul])

end HeegaardRegionSystem

end TauCeti
