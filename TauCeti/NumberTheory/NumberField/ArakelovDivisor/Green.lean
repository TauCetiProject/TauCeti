/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic

/-!
# Green functions on the spectrum of the ring of integers

Every finite divisor on `Spec 𝓞 K` has empty complex support. Each complex fibre is a point,
so a smooth conjugation-invariant Green function amounts to one real number per infinite
place. The convention `g = -log ‖s‖²` gives twice the negative log norm at each embedding,
whereas an Arakelov coefficient already counts all embeddings at a place.

`ArakelovDivisor.greenEquiv` combines this change of coordinates with
`WeilDivisor.fractionalIdealDivisorAddEquiv`. It identifies the two principal divisor maps
and hence gives `ArakelovPicardGroup.arithmeticChowEquiv`. The degree of a class is the
sum of the finite multiplicities weighted by log residue cardinalities plus half the sum
of the Green values over all embeddings.

## References

* H. Gillet and C. Soulé, *Arithmetic intersection theory*, §§3.3.2–3.3.4, 3.4.3.
* L. Szpiro, *Degrés, intersections, hauteurs*, §§1.1–1.2.
-/

public noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti

open AlgebraicGeometry WeilDivisor

variable (K : Type*) [Field K] [NumberField K]

namespace ArakelovDivisor

/-- Arakelov divisors as pairs of a Weil divisor and a Green function on `Spec 𝓞 K`.
The Green coordinate at `v` is the value at either embedding inducing `v`. -/
def greenEquiv : ArakelovDivisor K ≃+
    WeilDivisor (HeightOneSpectrum (𝓞 K)) × (InfinitePlace K → ℝ) where
  toFun D := (fractionalIdealDivisorAddEquiv (𝓞 K) K (Additive.ofMul D.finitePart),
    fun v ↦ 2 * (D.infinitePart v / v.mult))
  invFun P := ⟨((fractionalIdealDivisorAddEquiv (𝓞 K) K).symm P.1).toMul,
    fun v ↦ v.mult * P.2 v / 2⟩
  left_inv D := by
    refine ArakelovDivisor.ext ?_ ?_
    · simp only [AddEquiv.symm_apply_apply, toMul_ofMul]
    funext v
    have hv : (v.mult : ℝ) ≠ 0 := InfinitePlace.mult_coe_ne_zero
    dsimp
    field_simp
  right_inv P := by
    refine Prod.ext (by simp only [ofMul_toMul, AddEquiv.apply_symm_apply]) ?_
    funext v
    have hv : (v.mult : ℝ) ≠ 0 := InfinitePlace.mult_coe_ne_zero
    dsimp
    field_simp
  map_add' D E := by
    refine Prod.ext (by simp) ?_
    funext v
    simp [add_div, mul_add]

variable {K}

@[simp] theorem greenEquiv_apply (D : ArakelovDivisor K) :
    greenEquiv K D = (fractionalIdealDivisor (𝓞 K) K (Additive.ofMul D.finitePart),
      fun v ↦ 2 * (D.infinitePart v / v.mult)) := by
  simp [greenEquiv]

@[simp] theorem finitePart_greenEquiv_symm (D : WeilDivisor (HeightOneSpectrum (𝓞 K)))
    (g : InfinitePlace K → ℝ) :
    ((greenEquiv K).symm (D, g)).finitePart =
      ((fractionalIdealDivisorAddEquiv (𝓞 K) K).symm D).toMul := (rfl)

@[simp] theorem infinitePart_greenEquiv_symm (D : WeilDivisor (HeightOneSpectrum (𝓞 K)))
    (g : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    ((greenEquiv K).symm (D, g)).infinitePart v = v.mult * g v / 2 := (rfl)

variable (K) in
/-- The arithmetic principal divisor of a rational function on `Spec 𝓞 K`, including
the Green function `-log |f|²`. -/
def arithmeticPrincipal : Additive Kˣ →+
    WeilDivisor (HeightOneSpectrum (𝓞 K)) × (InfinitePlace K → ℝ) :=
  (greenEquiv K).toAddMonoidHom.comp (principal K)

@[simp] theorem arithmeticPrincipal_apply (f : Additive Kˣ) :
    arithmeticPrincipal K f = ((OrderSystem.ofDedekindDomain (𝓞 K) K).principalDivisor f,
      fun v ↦ -Real.log ((v (f.toMul : K)) ^ 2)) := by
  simp only [arithmeticPrincipal, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    greenEquiv_apply, finitePart_principal, fractionalIdealDivisor_toPrincipalIdeal,
    ofMul_toMul, infinitePart_principal_div_mult, Real.log_pow, Nat.cast_ofNat, mul_neg]

/-- The degree in Weil and Green coordinates, with each complex place counted twice
in the sum over embeddings. -/
theorem degree_greenEquiv_symm (D : WeilDivisor (HeightOneSpectrum (𝓞 K)))
    (g : InfinitePlace K → ℝ) :
    degree K ((greenEquiv K).symm (D, g)) =
      D.sum (fun v n ↦ (n : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) +
        (∑ σ : K →+* ℂ, g (InfinitePlace.mk σ)) / 2 := by
  classical
  rw [degree_apply]
  congr 1
  · simp only [finitePart_greenEquiv_symm, fractionalIdealDivisorAddEquiv_symm_apply,
      toMul_ofMul, Units.val_mk0, Finsupp.prod, map_prod, Rat.cast_prod, map_zpow₀,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
    rw [Real.log_prod]
    · simp [Real.log_zpow, Finsupp.sum]
    · intro v _
      exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
  · rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
      Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul,
      infinitePart_greenEquiv_symm]

end ArakelovDivisor

open ArakelovDivisor

/-- The integral arithmetic Chow group of codimension one on `Spec 𝓞 K` in
Weil and Green coordinates, modulo arithmetic principal divisors. -/
abbrev RingOfIntegersArithmeticChowGroup :=
  (WeilDivisor (HeightOneSpectrum (𝓞 K)) × (InfinitePlace K → ℝ)) ⧸
    (arithmeticPrincipal K).range

namespace ArakelovPicardGroup

/-- The compactified Picard group identifies with the arithmetic Chow group
of codimension one on the arithmetic base. -/
def arithmeticChowEquiv : ArakelovPicardGroup K ≃+ RingOfIntegersArithmeticChowGroup K :=
  QuotientAddGroup.congr _ _ (greenEquiv K) (AddMonoidHom.map_range _ _)

variable {K}

@[simp] theorem arithmeticChowEquiv_mk (D : ArakelovDivisor K) :
    arithmeticChowEquiv K (mk K D) = QuotientAddGroup.mk (greenEquiv K D) := by
  rw [← coe_eq_mk]
  exact QuotientAddGroup.congr_mk _ _ (greenEquiv K) (AddMonoidHom.map_range _ _) D

@[simp] theorem arithmeticChowEquiv_symm_mk
    (P : WeilDivisor (HeightOneSpectrum (𝓞 K)) × (InfinitePlace K → ℝ)) :
    (arithmeticChowEquiv K).symm (QuotientAddGroup.mk P) = mk K ((greenEquiv K).symm P) := by
  rw [AddEquiv.symm_apply_eq, arithmeticChowEquiv_mk, AddEquiv.apply_symm_apply]

end ArakelovPicardGroup

namespace RingOfIntegersArithmeticChowGroup

variable {K}

/-- The finite principal divisor alone represents the purely archimedean class with
Green function `2 log |f|`. In particular a rational prime gives the constant `2 log p`. -/
theorem mk_principalDivisor_zero (f : Additive Kˣ) :
    (QuotientAddGroup.mk ((OrderSystem.ofDedekindDomain (𝓞 K) K).principalDivisor f,
        (0 : InfinitePlace K → ℝ)) : RingOfIntegersArithmeticChowGroup K) =
      QuotientAddGroup.mk (0, fun v : InfinitePlace K ↦ 2 * Real.log (v (f.toMul : K))) := by
  symm
  apply QuotientAddGroup.eq.mpr
  refine ⟨f, ?_⟩
  ext1
  · simp
  · funext v
    simp [Real.log_pow]

end RingOfIntegersArithmeticChowGroup

end TauCeti
