/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Green
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Localization of the arithmetic Chow group of a ring of integers

Removing primes from the arithmetic base discards their finite coefficients and leaves
the Green function unchanged. For finite `S` this computes the arithmetic divisor classes
of the open complement of `S` in `Spec 𝓞 K`. The divisor calculation works for any set
of primes, since each divisor has finite support.

* `RingOfIntegersArithmeticChowGroup.localizationEquiv` identifies the quotient by classes
  supported on the removed primes with divisors away from them modulo restricted principal
  divisors.
* `RingOfIntegersArithmeticChowGroup.localizedDegree` takes values modulo the rational span
  of the logarithms of the rational primes below `S`. This is the degree needed on the
  normalization of a horizontal arithmetic curve over a localized base.

## References

* H. Gillet and C. Soulé, *Arithmetic intersection theory*, §§3.3–3.4.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Remark 8.5 and §9.1.
-/

public noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.RingOfIntegersArithmeticChowGroup

open AlgebraicGeometry WeilDivisor ArakelovDivisor ArakelovPicardGroup

variable {K : Type*} [Field K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- Restrict a Weil divisor to the primes outside `S`, retaining all Green values. -/
def restrictDivisor :
    WeilDivisor (HeightOneSpectrum (𝓞 K)) × (InfinitePlace K → ℝ) →+
      WeilDivisor (↥Sᶜ) × (InfinitePlace K → ℝ) :=
  (pullback (Subtype.val_injective : Function.Injective (@Subtype.val _ (· ∉ S)))).prodMap
    (AddMonoidHom.id _)

@[simp] theorem restrictDivisor_apply (P : WeilDivisor (HeightOneSpectrum (𝓞 K)) ×
    (InfinitePlace K → ℝ)) :
    restrictDivisor S P = (pullback Subtype.val_injective P.1, P.2) := (rfl)

variable [NumberField K]

/-- Arithmetic divisors away from `S` modulo the principal divisors of elements of `Kˣ`.
The orders of a rational function at the removed primes are unrestricted. -/
abbrev Localized :=
  (WeilDivisor (↥Sᶜ) × (InfinitePlace K → ℝ)) ⧸
    (arithmeticPrincipal K).range.map (restrictDivisor S)

/-- Restriction of arithmetic divisor classes away from `S`. -/
def restrict : RingOfIntegersArithmeticChowGroup K →+ Localized S :=
  QuotientAddGroup.map _ _ (restrictDivisor S) (AddSubgroup.le_comap_map _ _)

@[simp] theorem restrict_mk (P : WeilDivisor (HeightOneSpectrum (𝓞 K)) ×
    (InfinitePlace K → ℝ)) :
    restrict S (QuotientAddGroup.mk P) = QuotientAddGroup.mk (restrictDivisor S P) :=
  QuotientAddGroup.map_mk _ _ _ _ _

/-- Every arithmetic class away from `S` extends across `S`. -/
theorem restrict_surjective : Function.Surjective (restrict S) := by
  apply QuotientAddGroup.map_surjective_of_surjective
  apply QuotientAddGroup.mk_surjective.comp
  rintro ⟨D, g⟩
  exact ⟨(WeilDivisor.pushforward Subtype.val D, g), by simp⟩

/-- The subgroup of classes represented by vertical divisors over `S` with zero Green
function. Other representatives of such a class need not be supported on `S`. -/
def supported : AddSubgroup (RingOfIntegersArithmeticChowGroup K) :=
  (restrictDivisor S).ker.map (QuotientAddGroup.mk' (arithmeticPrincipal K).range)

theorem mem_supported_iff {x : RingOfIntegersArithmeticChowGroup K} :
    x ∈ supported S ↔ ∃ D : WeilDivisor (HeightOneSpectrum (𝓞 K)), ↑D.support ⊆ S ∧
      QuotientAddGroup.mk (D, (0 : InfinitePlace K → ℝ)) = x := by
  rw [supported, AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨D, g⟩, h, rfl⟩
    rw [AddMonoidHom.mem_ker, restrictDivisor_apply, Prod.mk_eq_zero] at h
    dsimp only at h
    obtain ⟨hd, hg⟩ := h
    refine ⟨D, ?_, by simp [hg]⟩
    intro v hv
    by_contra hn
    exact Finsupp.mem_support_iff.mp hv ((pullback_eq_zero_iff _).mp hd ⟨v, hn⟩)
  · rintro ⟨D, hD, rfl⟩
    refine ⟨(D, 0), ?_, rfl⟩
    rw [AddMonoidHom.mem_ker, restrictDivisor_apply, Prod.mk_eq_zero]
    exact ⟨(pullback_eq_zero_iff _).mpr fun v ↦
      Finsupp.notMem_support_iff.mp fun hv ↦ v.property (hD hv), rfl⟩

/-- The kernel of restriction consists precisely of the supported classes. -/
theorem ker_restrict : (restrict S).ker = supported S := by
  rw [restrict, QuotientAddGroup.ker_map, AddSubgroup.comap_map_eq,
    AddSubgroup.map_sup, QuotientAddGroup.map_mk'_self, sup_eq_right.mpr bot_le]
  rfl

/-- Localization for codimension-one arithmetic Chow groups of rings of integers. -/
def localizationEquiv : (RingOfIntegersArithmeticChowGroup K ⧸ supported S) ≃+ Localized S :=
  QuotientAddGroup.liftEquiv _ (restrict_surjective S) (ker_restrict S).symm

@[simp] theorem localizationEquiv_mk (x : RingOfIntegersArithmeticChowGroup K) :
    localizationEquiv S (QuotientAddGroup.mk x) = restrict S x :=
  QuotientAddGroup.liftEquiv_coe _ _ _ _

@[simp] theorem localizationEquiv_symm_restrict (x : RingOfIntegersArithmeticChowGroup K) :
    (localizationEquiv S).symm (restrict S x) = QuotientAddGroup.mk x :=
  (AddEquiv.symm_apply_eq _).mpr (localizationEquiv_mk S x).symm

/-- Extend a localized representative by zero at the removed primes. -/
@[simp] theorem localizationEquiv_symm_mk (D : WeilDivisor (↥Sᶜ)) (g : InfinitePlace K → ℝ) :
    (localizationEquiv S).symm (QuotientAddGroup.mk (D, g)) =
      QuotientAddGroup.mk (QuotientAddGroup.mk (WeilDivisor.pushforward Subtype.val D, g)) := by
  apply (AddEquiv.symm_apply_eq _).mpr
  simp

/-- Rational span of the ambiguity in the arithmetic degree after removing the primes in `S`. -/
abbrev logPrimeSpan : Submodule ℚ ℝ :=
  Submodule.span ℚ ((fun v ↦ Real.log (rationalPrimeBelow v)) '' S)

/-- A removed prime contributes a multiple of the logarithm of its residue characteristic. -/
theorem log_absNorm_mem_logPrimeSpan {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    Real.log (Ideal.absNorm v.asIdeal) ∈ logPrimeSpan S := by
  rw [absNorm_eq_rationalPrimeBelow_pow, Nat.cast_pow, Real.log_pow, ← nsmul_eq_mul]
  exact (logPrimeSpan S).nsmul_mem (Submodule.subset_span ⟨v, hv, rfl⟩) _

/-- The degree of any supported class vanishes modulo the base logarithms. -/
theorem degree_mem_logPrimeSpan {x : RingOfIntegersArithmeticChowGroup K}
    (hx : x ∈ supported S) :
    degree K ((arithmeticChowEquiv K).symm x) ∈ logPrimeSpan S := by
  obtain ⟨D, hD, rfl⟩ := (mem_supported_iff S).mp hx
  rw [arithmeticChowEquiv_symm_mk, degree_mk, degree_greenEquiv_symm]
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_div, add_zero, Finsupp.sum]
  exact Submodule.sum_mem _ fun v hv ↦ by
    rw [← zsmul_eq_mul]
    exact (logPrimeSpan S).toAddSubgroup.zsmul_mem (log_absNorm_mem_logPrimeSpan S (hD hv)) _

/-- The rational span of the degrees lost under restriction is exactly the span of the
base logarithms. A prime of higher residue degree gives the same rational direction. -/
theorem span_degree_supported :
    Submodule.span ℚ ((fun x ↦ degree K ((arithmeticChowEquiv K).symm x)) '' ↑(supported S)) =
      logPrimeSpan S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact degree_mem_logPrimeSpan S hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    have hf : (v.asIdeal.inertiaDeg ℤ : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (v.asIdeal.inertiaDeg_pos ℤ).ne'
    apply (Submodule.smul_mem_iff _ hf).mp
    apply Submodule.subset_span
    refine ⟨QuotientAddGroup.mk (ofPoint v, (0 : InfinitePlace K → ℝ)),
      (mem_supported_iff S).mpr ⟨ofPoint v, ?_, rfl⟩, ?_⟩
    · simpa using hv
    · dsimp only
      rw [arithmeticChowEquiv_symm_mk, degree_mk, degree_greenEquiv_symm]
      simp [Finsupp.sum, ← coeff_eq_apply, absNorm_eq_rationalPrimeBelow_pow,
        Real.log_pow, Rat.smul_def]

/-- Arithmetic degree on the localized base, computed by any extension across `S`. -/
def localizedDegree : Localized S →+ ℝ ⧸ logPrimeSpan S :=
  (QuotientAddGroup.lift (supported S)
    ((logPrimeSpan S).mkQ.toAddMonoidHom.comp
      ((ArakelovPicardGroup.degree K).comp (arithmeticChowEquiv K).symm.toAddMonoidHom))
    (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (degree_mem_logPrimeSpan S hx))).comp
      (localizationEquiv S).symm.toAddMonoidHom

@[simp] theorem localizedDegree_restrict (x : RingOfIntegersArithmeticChowGroup K) :
    localizedDegree S (restrict S x) =
      Submodule.Quotient.mk (degree K ((arithmeticChowEquiv K).symm x)) := by
  rw [localizedDegree, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    localizationEquiv_symm_restrict]
  exact QuotientAddGroup.lift_mk _ _ _

/-- Compute the localized degree directly on an arithmetic divisor away from `S`.
The Green function contributes half its sum over **all** complex embeddings. -/
@[simp] theorem localizedDegree_mk (D : WeilDivisor (↥Sᶜ)) (g : InfinitePlace K → ℝ) :
    localizedDegree S (QuotientAddGroup.mk (D, g)) =
      Submodule.Quotient.mk
        (D.sum (fun v n ↦ (n : ℝ) * Real.log (Ideal.absNorm v.val.asIdeal)) +
          (∑ σ : K →+* ℂ, g (InfinitePlace.mk σ)) / 2) := by
  have h := localizedDegree_restrict S
    (QuotientAddGroup.mk (WeilDivisor.pushforward Subtype.val D, g))
  rw [restrict_mk, restrictDivisor_apply, arithmeticChowEquiv_symm_mk, degree_mk,
    degree_greenEquiv_symm] at h
  simp only [pullback_pushforward] at h
  rw [WeilDivisor.pushforward_apply, Finsupp.sum_mapDomain_index_inj Subtype.val_injective] at h
  exact h

end TauCeti.RingOfIntegersArithmeticChowGroup
