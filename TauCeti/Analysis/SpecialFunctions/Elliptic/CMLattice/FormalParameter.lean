/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Multiplier
public import TauCeti.RingTheory.PowerSeries.CongruencePart
public import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.ComplexMultiplication.NormPairClosure

/-!
# The formal parameter of a CM lattice at a prime

Let `d ≡ 7 mod 8` be a prime, `(L, t, a₁)` a CM lattice for `d` (`PeriodPair.IsCMLattice`), `p` a
prime and `q = TauCeti.ComplexMultiplication.primeNorm d p` the norm of a prime of `ℚ(√-d)` above
`p`. Let `ι : ℂ →+* K` be a ring homomorphism into an ultrametric normed field with `‖p‖ < 1`, such
as `ℂ_p`, with closed unit ball `𝒪`. Write `Θ` and `y` for the Taylor series at `0` of
`L.translatedTheta t` and `L.translatedY t a₁`, read through `ι`, and `𝒪⟦y⟧` for the ring of series
in `y` with coefficients in `𝒪` (`PowerSeries.substSubring`).

For `ζ ^ (q - 1) = 1` the pair `(ζ, ζ ^ (p + 1))` is a limit of pairs `(ι α, ι (α conj α))` with `α`
in the integers of `ℚ(√-d)`, so the multiplication `z ↦ ζ z` acts integrally on `y` and `Θ`. The
**formal parameter** `T` is the part of `y` in the degrees `≡ 1 mod q - 1`. When `K` contains the
`(q - 1)`-th roots of unity, `T` is the mean of the series `ζ⁻¹ y (ζ z)` over these roots `ζ`, so it
lies in `𝒪⟦y⟧`; as `T = z + O(z²)`, it then generates the same ring.

In the namespace `PeriodPair.IsCMLattice`, for `ζ ^ (q - 1) = 1`:
* `rescale_map_taylorSeries_translatedY_mem_substSubring_of_pow_eq_one`: `y (ζ z) ∈ 𝒪⟦y⟧`.
* `map_taylorSeries_translatedTheta_mul_powOf_rescale_mem_substSubring_of_pow_eq_one`:
  `exp (ζ ^ (-(p + 1)) g (ζ z) - g (z)) ∈ 𝒪⟦y⟧` for `g = -log Θ`, written with
  `PowerSeries.powOf`.

The formal parameter:
* `PeriodPair.formalParameter`: the formal parameter `T`, defined for `ι` into any commutative ring.
* `PeriodPair.coeff_formalParameter`: the coefficients of `T`.
* `PeriodPair.rescale_formalParameter`: `T (ζ z) = ζ T (z)` for `ζ ^ (q - 1) = 1`.
* `PeriodPair.IsCMLattice.substSubring_formalParameter_eq`: `𝒪⟦T⟧ = 𝒪⟦y⟧`, when `K` contains the
  `(q - 1)`-th roots of unity.

## Provenance

Adapted from `New.CMLattice.rescale_translatedY_mem_of_pow_eq_one`,
`New.CMLattice.expSubst_rescale_sub_mem_of_pow_eq_one`, `New.CMLattice.formalParam` and
`New.CMLattice.isSeriesGenerator_formalParam` in `src/Lib/CM/FormalGroup/FormalParameter.lean` of
leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic,
PBC), which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0). There they are
stated over `ℂ_[p]`. Here the parameter is defined over any commutative ring, and the integrality
statements are over any ultrametric normed field with `‖p‖ < 1`, with enough roots of unity for
those on the parameter.
-/

public section

open Complex PowerSeries TauCeti TauCeti.ComplexMultiplication
open scoped ComplexConjugate

namespace PeriodPair

variable {L : PeriodPair} {d p : ℕ} [Fact d.Prime] {t a₁ : ℂ}

namespace IsCMLattice

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [Fact p.Prime]

/-- For a CM lattice, a root of unity `ζ` of order dividing `q_p - 1` gives a pair
`(ζ, ζ ^ (p + 1))` in the closure of the pairs `(ι α, ι (α conj α))` over the multipliers `α`. -/
theorem mem_closure_image_leftOrder_of_pow_eq_one (h : L.IsCMLattice d t a₁) (hp : ‖(p : K)‖ < 1)
    (ι : ℂ →+* K) {ζ : K} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (ζ, ζ ^ (p + 1)) ∈ closure ((fun α : ℂ ↦ (ι α, ι (α * conj α))) ''
      (L.lattice.leftOrder : Set ℂ)) :=
  closure_mono (Set.image_mono (complexOrder_le_leftOrder_of_cmOmega_mul_mem
    fun _ hl ↦ h.isCMPoint.cmOmega_mul_mem hl))
    (mem_closure_image_of_pow_primeNorm_sub_one_eq_one _ hp ι hζ)

/-- **Roots of unity act integrally on `y`**. If `ζ ^ (q_p - 1) = 1`, then `y (ζ z) ∈ 𝒪⟦y⟧`. -/
theorem rescale_map_taylorSeries_translatedY_mem_substSubring_of_pow_eq_one
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hp : ‖(p : K)‖ < 1) (ι : ℂ →+* K) {ζ : K}
    (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).rescale ζ ∈
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  refine h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_closure hd
    (Fact.out : d.Prime).squarefree ι ?_
  refine map_mem_closure continuous_fst (h.mem_closure_image_leftOrder_of_pow_eq_one hp ι hζ) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact ⟨α, hα, rfl⟩

/-- **Roots of unity act integrally on `θ`**. For `ζ ^ (q_p - 1) = 1` and `s = ζ ^ (-(p + 1))`, the
series `θ (z) / θ (ζ z) ^ s = exp (s g (ζ z) - g (z))`, where `g = -log θ`, lies in `𝒪⟦y⟧`. -/
theorem map_taylorSeries_translatedTheta_mul_powOf_rescale_mem_substSubring_of_pow_eq_one
    [Algebra ℚ K] (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hp : ‖(p : K)‖ < 1) (ι : ℂ →+* K)
    {ζ : K} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (taylorSeries (L.translatedTheta t) 0).map ι *
        powOf (((taylorSeries (L.translatedTheta t) 0).map ι).rescale ζ) (-ζ⁻¹ ^ (p + 1)) ∈
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  have hζ₀ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hζ
    exact zero_ne_one hζ
  have hΘ := L.constantCoeff_map_taylorSeries_translatedTheta h.isNormalizedPointed.notMem ι
  -- Apply the integrality for limits of multipliers to `ζ⁻¹`, then replace `z` by `ζ z`.
  have h_inv := h.rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring_of_mem_closure
    hd (Fact.out : d.Prime).squarefree ι
    (h.mem_closure_image_leftOrder_of_pow_eq_one (p := p) hp ι (ζ := ζ⁻¹) (by simp [hζ]))
  have h_rescale := rescale_mem_substSubring
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_pow_eq_one hd hp ι hζ) h_inv
  rwa [map_mul, rescale_rescale, inv_mul_cancel₀ hζ₀, rescale_one, RingHom.id_apply,
    rescale_powOf hΘ] at h_rescale

end IsCMLattice

section Algebra

variable {R : Type*} [CommRing R]

variable (L d p t a₁) in
/-- The **formal parameter** `T` of `(L, t, a₁)` at `p`: the part of the Taylor series at `0` of
`L.translatedY t a₁`, read through `ι`, in the degrees `≡ 1 mod q_p - 1`, for
`q_p = primeNorm d p`. For a CM lattice with `d ≡ 7 mod 8`, a prime `p`, and `R` an ultrametric
normed field with `‖p‖ < 1` that contains the `(q_p - 1)`-th roots of unity, it generates the same
ring of integral series as `y` (`PeriodPair.IsCMLattice.substSubring_formalParameter_eq`). -/
noncomputable def formalParameter (ι : ℂ →+* R) : R⟦X⟧ :=
  congruencePart (primeNorm d p - 1) 1 ((taylorSeries (L.translatedY t a₁) 0).map ι)

variable (L d p t a₁) in
/-- Unfolding lemma for `PeriodPair.formalParameter`. -/
theorem formalParameter_def (ι : ℂ →+* R) : L.formalParameter d p t a₁ ι =
    congruencePart (primeNorm d p - 1) 1 ((taylorSeries (L.translatedY t a₁) 0).map ι) := (rfl)

/-- The coefficient of the formal parameter in degree `n` is that of `y` when `n ≡ 1 mod q_p - 1`,
and `0` otherwise. -/
@[simp]
theorem coeff_formalParameter (ι : ℂ →+* R) (n : ℕ) :
    coeff n (L.formalParameter d p t a₁ ι) =
      if n ≡ 1 [MOD primeNorm d p - 1] then
        coeff n ((taylorSeries (L.translatedY t a₁) 0).map ι) else 0 := by
  rw [formalParameter_def, coeff_congruencePart]

theorem coeff_formalParameter_of_modEq {n : ℕ} (hn : n ≡ 1 [MOD primeNorm d p - 1])
    (ι : ℂ →+* R) : coeff n (L.formalParameter d p t a₁ ι) =
      coeff n ((taylorSeries (L.translatedY t a₁) 0).map ι) := by
  simp [hn]

theorem coeff_formalParameter_of_not_modEq {n : ℕ} (hn : ¬n ≡ 1 [MOD primeNorm d p - 1])
    (ι : ℂ →+* R) : coeff n (L.formalParameter d p t a₁ ι) = 0 := by
  simp [hn]

/-- The formal parameter has only terms in degrees `≡ 1 mod q_p - 1`. -/
@[simp]
theorem congruencePart_formalParameter (ι : ℂ →+* R) :
    congruencePart (primeNorm d p - 1) 1 (L.formalParameter d p t a₁ ι) =
      L.formalParameter d p t a₁ ι := by
  rw [formalParameter_def, congruencePart_congruencePart_self]

/-- `T (ζ z) = ζ T (z)` for `ζ ^ (q_p - 1) = 1`. -/
theorem rescale_formalParameter (ι : ℂ →+* R) {ζ : R} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (L.formalParameter d p t a₁ ι).rescale ζ = ζ • L.formalParameter d p t a₁ ι := by
  rw [formalParameter_def, rescale_congruencePart_of_pow_eq_one hζ, pow_one]

/-- The formal parameter has no constant term. -/
theorem IsNormalizedPointed.constantCoeff_formalParameter (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* R) : constantCoeff (L.formalParameter d p t a₁ ι) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalParameter, coeff_zero_eq_constantCoeff_apply,
    (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y, ite_self]

/-- The linear coefficient of the formal parameter is `1`. -/
theorem IsNormalizedPointed.coeff_one_formalParameter (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* R) : coeff 1 (L.formalParameter d p t a₁ ι) = 1 := by
  rw [coeff_formalParameter_of_modEq (Nat.ModEq.refl 1),
    (h.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y]

end Algebra

namespace IsCMLattice

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [Fact p.Prime]
  [HasEnoughRootsOfUnity K (primeNorm d p - 1)]

/-- The formal parameter is an integral series in `y`. -/
theorem formalParameter_mem_substSubring (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hp : ‖(p : K)‖ < 1) (ι : ℂ →+* K) :
    L.formalParameter d p t a₁ ι ∈
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  have hp' : p.Prime := Fact.out
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (primeNorm d p - 1)
  have hζ_norm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one (NeZero.ne _)
  have hm_norm : ‖((primeNorm d p - 1 : ℕ) : K)‖ = 1 :=
    IsUltrametricDist.norm_natCast_eq_one_of_coprime hp (coprime_primeNorm_sub_one hp'.ne_zero)
  rw [formalParameter_def]
  refine congruencePart_mem_of_forall_rescale_mem hζ ?_ ?_ (fun a _ ↦ ?_) 1
  · exact C_mem_substSubring_iff.2 (Subring.mem_unitClosedBall.2
      (by rw [norm_inv, hm_norm, inv_one]))
  · exact C_mem_substSubring_iff.2 (Subring.mem_unitClosedBall.2
      (by rw [norm_inv, hζ_norm, inv_one]))
  · exact h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_pow_eq_one hd hp ι
      (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])

/-- **The formal parameter generates `𝒪⟦y⟧`**: `𝒪⟦T⟧ = 𝒪⟦y⟧`. -/
theorem substSubring_formalParameter_eq (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hp : ‖(p : K)‖ < 1) (ι : ℂ →+* K) :
    substSubring (Subring.unitClosedBall K) (L.formalParameter d p t a₁ ι)
        (h.isNormalizedPointed.constantCoeff_formalParameter ι) =
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y :=
  substSubring_eq_of_mem
    (by simp [(h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
      ι).coeff_one_y]) _
    (h.formalParameter_mem_substSubring hd hp ι) (u := 1)
    (by simp [h.isNormalizedPointed.coeff_one_formalParameter])

end IsCMLattice

end PeriodPair
