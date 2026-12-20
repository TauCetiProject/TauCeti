/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import TauCeti.Algebra.MonoidAlgebra.TorusMutation
public import TauCeti.Algebra.MonoidAlgebra.Valuation

import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Tropicalisation of torus mutations

Let `R[L]` be the group algebra of a lattice `L`, a domain, with fraction field `K`. A weight
`w₀ : L →+ Γ` into a linearly ordered abelian group gives the valuation of `K` sending a Laurent
polynomial to the least weight of a monomial in it (`AddMonoidAlgebra.fractionWeightValuation`).
These are the points of the tropicalisation of the torus `Spec R[L]`.

The torus mutation with exchange exponent `v` and weight `w` (with `w v = 0`) acts on characters
by `z^a ↦ z^a (1 + z^v)^(w a)` (`TauCeti.torusMutationEquiv`). Its tropicalisation is the
piecewise linear map
`TauCeti.tropicalTorusMutation v w w₀ = w₀ + min 0 (w₀ v) • w`
on weights: pulling back the valuation of `w₀` along the mutation gives the valuation of
`tropicalTorusMutation v w w₀`. The map is the identity on the half-space `w₀ v ≥ 0` and is
linear on the half-space `w₀ v ≤ 0`, and it is inverted by the tropical mutation with weight
`-w`. Hacking and Keel write the mutation as `z^{m'} ↦ z^{m'} (1 + z^m)^{-⟨m', n⟩}` for `n ∈ N`
and `m ∈ n^⊥`; with `v = m` and `w = -⟨-, n⟩` the tropical mutation is their
`w₀ ↦ w₀ - min(0, ⟨m, w₀⟩) n`.

The theorem is stated for any ring endomorphism of `K` with the character formula of the
mutation. It applies to the pullback of rational functions along the rational mutation map
`TauCeti.torusMutationPartialIso`, which gives
`TauCeti.fractionWeightValuation_torusMutationPartialIso_functionFieldMap`. The coefficient ring
is any commutative ring, of any characteristic, whose group algebra `R[L]` is a domain.

## Main declarations

* `TauCeti.tropicalTorusMutation`: the tropical mutation of weights.
* `TauCeti.tropicalTorusMutation_tropicalTorusMutation_neg`: tropical mutation with weight `-w`
  inverts tropical mutation with weight `w`.
* `TauCeti.weightValuation_torusExchangeFactor`: the exchange binomial `1 + z^v` has value
  `min 0 (w₀ v)`.
* `TauCeti.weightValuation_le_fractionWeightValuation_of_map_single`: a ring homomorphism
  multiplying each monomial `z^a` by `H ^ k a` raises valuations by at most the shift of weights
  `w₀ ↦ w₀ + γ • k`, where `γ` is the value of `H`.
* `TauCeti.fractionWeightValuation_map_of_map_single`: the valuation of `w₀` pulled back along an
  endomorphism of `K` with the character formula of the torus mutation is the valuation of
  `tropicalTorusMutation v w w₀`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2,
  §3.2, equation (3-7), and Example 3-10.
* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*, Algebraic
  Geometry 2 (2015), §2.
-/

public section

noncomputable section

open AddMonoidAlgebra
open scoped AddMonoidAlgebra

namespace TauCeti

variable {R L Γ : Type*} [CommRing R] [AddCommGroup L] [AddCommGroup Γ] [LinearOrder Γ]

section Tropical

/-- The tropical mutation of a weight `w₀ : L →+ Γ` for the exchange exponent `v` and the
mutation weight `w`: the weight `w₀ + min 0 (w₀ v) • w`. -/
def tropicalTorusMutation (v : L) (w : L →+ ℤ) (w₀ : L →+ Γ) : L →+ Γ :=
  w₀ + (zmultiplesHom Γ (min 0 (w₀ v))).comp w

/-- The value of the tropical mutation on a character. -/
@[simp]
theorem tropicalTorusMutation_apply (v : L) (w : L →+ ℤ) (w₀ : L →+ Γ) (a : L) :
    tropicalTorusMutation v w w₀ a = w₀ a + w a • min 0 (w₀ v) :=
  (rfl)

/-- The tropical mutation does not change the weight of the exchange exponent. -/
theorem tropicalTorusMutation_apply_self {v : L} {w : L →+ ℤ} (hv : w v = 0) (w₀ : L →+ Γ) :
    tropicalTorusMutation v w w₀ v = w₀ v := by
  simp [hv]

/-- On the half-space `w₀ v ≥ 0` the tropical mutation is the identity. -/
theorem tropicalTorusMutation_of_nonneg (v : L) (w : L →+ ℤ) {w₀ : L →+ Γ} (h : 0 ≤ w₀ v) :
    tropicalTorusMutation v w w₀ = w₀ := by
  ext a
  simp [min_eq_left h]

/-- On the half-space `w₀ v ≤ 0` the tropical mutation is the linear map `w₀ ↦ w₀ + w₀ v • w`. -/
theorem tropicalTorusMutation_of_nonpos (v : L) (w : L →+ ℤ) {w₀ : L →+ Γ} (h : w₀ v ≤ 0) :
    tropicalTorusMutation v w w₀ = w₀ + (zmultiplesHom Γ (w₀ v)).comp w := by
  rw [tropicalTorusMutation, min_eq_right h]

/-- The tropical mutation with the negated weight inverts the tropical mutation. -/
@[simp]
theorem tropicalTorusMutation_tropicalTorusMutation_neg {v : L} {w : L →+ ℤ} (hv : w v = 0)
    (w₀ : L →+ Γ) :
    tropicalTorusMutation v (-w) (tropicalTorusMutation v w w₀) = w₀ := by
  ext a
  simp [hv, neg_smul]

end Tropical

section Valuation

variable [IsOrderedAddMonoid Γ] [IsDomain R[L]]

/-- The exchange binomial `1 + z^v`, when nonzero, has value `min 0 (w₀ v)`: the least weight of
its two monomials `1` and `z^v`. -/
theorem weightValuation_torusExchangeFactor (w₀ : L →+ Γ) {v : L}
    (hfactor : torusExchangeFactor R v ≠ 0) :
    weightValuation w₀ (torusExchangeFactor R v) = ↑(min 0 (w₀ v)) := by
  classical
  have h1 : (1 : R) ≠ 0 := by
    intro h
    apply hfactor
    simp [torusExchangeFactor_def, one_def, h]
  rcases eq_or_ne v 0 with rfl | hv
  · have h2 : (1 + 1 : R) ≠ 0 := by
      intro h
      apply hfactor
      rw [torusExchangeFactor_def, one_def, ← single_add, h, single_zero]
    rw [torusExchangeFactor_def, one_def, ← single_add, weightValuation_single _ _ h2, map_zero,
      min_self]
  · have hsupp : (torusExchangeFactor R v).coeff.support = {0, v} := by
      rw [torusExchangeFactor_def, coeff_add, one_def, coeff_single, coeff_single]
      exact Finsupp.support_single_add_single hv.symm h1 h1
    rw [weightValuation_apply, AddMonoidAlgebra.infDegree, hsupp, Finset.inf_insert,
      Finset.inf_singleton, map_zero, WithTop.coe_min]

variable {K : Type*} [Field K] [Algebra R[L] K] [IsFractionRing R[L] K]

/-- Let `φ : R[L] →+* K` multiply each monomial `z^a` by `H ^ k a`, where `H` has value `γ`.
Then the valuation of `w₀` of `φ f` is at least the valuation of `f` for the shifted weight
`w₀ + γ • k`. -/
theorem weightValuation_le_fractionWeightValuation_of_map_single (w₀ : L →+ Γ) (k : L →+ ℤ)
    {H : K} {γ : Γ} (hH : fractionWeightValuation R w₀ H = γ) (φ : R[L] →+* K)
    (hφ : ∀ a r, φ (single a r) = algebraMap R[L] K (single a r) * H ^ k a) (f : R[L]) :
    weightValuation (w₀ + (zmultiplesHom Γ γ).comp k) f ≤
      fractionWeightValuation R w₀ (φ f) := by
  conv_rhs => rw [← sum_coeff_single f, Finsupp.sum, map_sum]
  refine AddValuation.map_le_sum _ fun a ha ↦ ?_
  rw [hφ, AddValuation.map_mul, fractionWeightValuation_algebraMap,
    weightValuation_single _ _ (Finsupp.mem_support_iff.mp ha),
    AddValuation.map_zpow_of_map_eq_coe _ hH, ← WithTop.coe_add, weightValuation_apply]
  exact Finset.inf_le (f := fun m ↦ ((w₀ + (zmultiplesHom Γ γ).comp k) m : WithTop Γ)) ha

omit [IsDomain R[L]] [IsFractionRing R[L] K] in
/-- For `H ≠ 0` and `k : L →+ ℤ` some ring homomorphism `R[L] →+* K` multiplies each monomial
`z^a` by `H ^ k a`. -/
private theorem exists_ringHom_map_single (k : L →+ ℤ) {H : K} (hH : H ≠ 0) :
    ∃ φ : R[L] →+* K, ∀ a r, φ (single a r) = algebraMap R[L] K (single a r) * H ^ k a := by
  let χ : Multiplicative L →* K :=
    { toFun a := algebraMap R[L] K (single a.toAdd 1) * H ^ k a.toAdd
      map_one' := by simp [← one_def]
      map_mul' a b := by
        simp only [toAdd_mul, map_add, zpow_add₀ hH]
        rw [show single (a.toAdd + b.toAdd) (1 : R) = single a.toAdd 1 * single b.toAdd 1 by
          rw [single_mul_single, mul_one], map_mul]
        ring }
  refine ⟨liftNCRingHom ((algebraMap R[L] K).comp singleZeroRingHom) χ
    fun _ _ ↦ Commute.all _ _, fun a r ↦ ?_⟩
  -- `singleZeroRingHom r` is `single 0 r` by definition.
  rw [liftNCRingHom_single, RingHom.comp_apply, show (singleZeroRingHom r : R[L]) = single 0 r
    from rfl]
  simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← mul_assoc, ← map_mul, single_mul_single, zero_add, mul_one]

omit [IsDomain R[L]] in
/-- For a ring homomorphism `φ` with the character formula of a torus mutation, the image of a
Laurent polynomial times a power of the exchange binomial is a Laurent polynomial. -/
private theorem exists_map_mul_pow_eq_algebraMap {v : L} (w : L →+ ℤ)
    (hfactor : torusExchangeFactor R v ≠ 0) (φ : R[L] →+* K)
    (hφ : ∀ a r, φ (single a r) = algebraMap R[L] K (single a r) *
      algebraMap R[L] K (torusExchangeFactor R v) ^ w a) (f : R[L]) :
    ∃ (n : ℕ) (g : R[L]),
      φ f * algebraMap R[L] K (torusExchangeFactor R v) ^ n = algebraMap R[L] K g := by
  set h := torusExchangeFactor R v
  have hH : algebraMap R[L] K h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R[L] K)).mpr hfactor
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨n₁, g₁, h₁⟩ := hf
    obtain ⟨n₂, g₂, h₂⟩ := hg
    refine ⟨n₁ + n₂, g₁ * h ^ n₂ + g₂ * h ^ n₁, ?_⟩
    rw [map_add, add_mul, map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂, pow_add]
    ring
  | single a r =>
    have hN : 0 ≤ w a + ((-w a).toNat : ℤ) := by omega
    refine ⟨(-w a).toNat, single a r * h ^ (w a + (-w a).toNat).toNat, ?_⟩
    rw [hφ, map_mul, map_pow, mul_assoc, ← zpow_natCast (algebraMap R[L] K h) (-w a).toNat,
      ← zpow_add₀ hH, ← zpow_natCast _ (w a + (-w a).toNat).toNat, Int.toNat_of_nonneg hN]

/-- **Tropicalisation of a torus mutation.** Let `F` be a ring endomorphism of the fraction field
of `R[L]` with the character formula `z^a ↦ z^a (1 + z^v)^(w a)` of the torus mutation, where
`w v = 0` and `1 + z^v ≠ 0`. Then pulling back the valuation of a weight `w₀` along `F` gives the
valuation of the tropical mutation `tropicalTorusMutation v w w₀ = w₀ + min 0 (w₀ v) • w`. -/
theorem fractionWeightValuation_map_of_map_single {v : L} (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) (F : K →+* K)
    (hF : ∀ a r, F (algebraMap R[L] K (single a r)) = algebraMap R[L] K (single a r) *
      algebraMap R[L] K (torusExchangeFactor R v) ^ w a) (w₀ : L →+ Γ) (x : K) :
    fractionWeightValuation R w₀ (F x) =
      fractionWeightValuation R (tropicalTorusMutation v w w₀) x := by
  set ι := algebraMap R[L] K
  set H := ι (torusExchangeFactor R v)
  set w₁ := tropicalTorusMutation v w w₀
  set γ := min 0 (w₀ v)
  have hH0 : H ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R[L] K)).mpr hfactor
  have hH : fractionWeightValuation R w₀ H = γ := by
    rw [fractionWeightValuation_algebraMap, weightValuation_torusExchangeFactor _ hfactor]
  have hH₁ : fractionWeightValuation R w₁ H = γ := by
    rw [fractionWeightValuation_algebraMap, weightValuation_torusExchangeFactor _ hfactor,
      tropicalTorusMutation_apply_self hv]
  -- `F` fixes the exchange binomial, since `w v = 0`.
  have hFH : F H = H := by
    simp only [H, torusExchangeFactor_def, map_add, map_one, hF, hv, zpow_zero, mul_one]
  -- The inverse on Laurent polynomials, `z^a ↦ z^a (1 + z^v)^(-w a)`.
  obtain ⟨ψ, hψ⟩ := exists_ringHom_map_single (R := R) (-w) hH0
  have hFψ : F.comp ψ = ι := by
    refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun a ↦ ?_) <;>
      rw [RingHom.comp_apply, hψ, map_mul, map_zpow₀, hF, hFH, AddMonoidHom.neg_apply, mul_assoc,
        ← zpow_add₀ hH0, add_neg_cancel, zpow_zero, mul_one]
  -- On Laurent polynomials the two valuations agree.
  have hpoly (f : R[L]) :
      fractionWeightValuation R w₀ (F (ι f)) = fractionWeightValuation R w₁ (ι f) := by
    apply le_antisymm
    · -- Write `F f * H ^ n = g`; then `ψ g = f * H ^ n`, and `ψ` raises valuations from `w₀`
      -- to `w₁`, while `H ^ n` has the same value for both weights.
      obtain ⟨n, g, hg⟩ := exists_map_mul_pow_eq_algebraMap w hfactor (F.comp ι)
        (fun a r ↦ hF a r) f
      have hψg : ψ g = ι f * H ^ n := by
        apply F.injective
        rw [← RingHom.comp_apply, hFψ, map_mul, map_pow, hFH, ← hg, RingHom.comp_apply]
      have hle := weightValuation_le_fractionWeightValuation_of_map_single (R := R) w₁ (-w) hH₁
        ψ hψ g
      have hw : w₁ + (zmultiplesHom Γ γ).comp (-w) = w₀ := by
        rw [← tropicalTorusMutation_tropicalTorusMutation_neg hv w₀, tropicalTorusMutation,
          tropicalTorusMutation_apply_self hv]
      rw [hw, ← fractionWeightValuation_algebraMap (F := K), ← hg, hψg, AddValuation.map_mul,
        AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hH, hH₁,
        RingHom.comp_apply] at hle
      exact (WithTop.add_le_add_iff_right (WithTop.coe_nsmul γ n ▸ WithTop.coe_ne_top)).mp hle
    · rw [fractionWeightValuation_algebraMap]
      exact weightValuation_le_fractionWeightValuation_of_map_single w₀ w hH (F.comp ι)
        (fun a r ↦ hF a r) f
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective R[L] x
  rw [map_div₀, AddValuation.map_div, AddValuation.map_div, hpoly, hpoly]

end Valuation

end TauCeti
