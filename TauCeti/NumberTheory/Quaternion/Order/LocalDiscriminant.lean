/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Order.Maximal
public import TauCeti.NumberTheory.Quaternion.Order.RamificationIndex
public import TauCeti.NumberTheory.Quaternion.Order.ReducedDiscriminant
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Reduced discriminants of maximal orders over a local field

Let `R` be a complete discrete valuation ring with finite residue field, `𝔭` its maximal ideal and
`K` its fraction field, and let `B = ℍ[K,c₁,c₂,c₃]`. If `B` is a division algebra, its valuation
ring `O`, the unique maximal order, has reduced discriminant `𝔭`. If `B` is split, the maximal
orders have reduced discriminant `R`. In both cases an order with that reduced discriminant is
maximal. The residue characteristic may be `2`.

## The division case

Write `v` for the normalized valuation of `K`, so that `x ↦ v(nrd x)` is a valuation of `B` with
ring of integers `O`, and let `y₀ ∈ O` have a uniformizer `ϖ` as reduced norm
(`TauCeti.QuaternionAlgebra.ramificationIdx_nrdValuation_eq_two`).

* `discrd O ⊆ 𝔭`. Otherwise `discrd O = R`, so `O` is its own trace dual. But `ϖ⁻¹ y₀ ∉ O` is in the
  trace dual, because the reduced traces of the elements of `y₀ O` lie in `𝔭`.
* Some `x ∈ O` has a reduced characteristic polynomial of unit discriminant. Otherwise every such
  polynomial has a double root modulo `𝔭`, as the residue field is finite, so `O = R + y₀ O`. Then
  `O = R + R y₀ + ϖ O`, and by Nakayama's lemma `O` has rank at most `2`.
* `𝔭 ⊆ discrd O`. For a commutator `z = t (x y - y x) ≠ 0`, with `t` in `K`, the cubic form
  `m(x, z, x z)` is `nrd z` times the discriminant of the reduced characteristic polynomial of `x`.
  For a suitable `t`, the reduced norm of `z` is a unit or a uniformizer, so `z ∈ O` and `discrd O`
  contains `nrd z`. By the first step `nrd z` is not a unit.

## Main results

* `TauCeti.QuaternionAlgebra.latticeCubic_integralElements`: the reduced discriminant of the
  valuation ring of a quaternion division algebra over a local field is `𝔭`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_maximalIdeal`: an order of a
  quaternion division algebra over a local field is maximal exactly when its reduced discriminant is
  `𝔭`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_one`: an order of a split quaternion
  algebra over a principal ideal domain is maximal exactly when its reduced discriminant is the unit
  ideal.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288 (2021), 13.3.11, 15.5.3 and
  15.5.4. The argument for the division case avoids the explicit basis of the valuation ring used
  there.
-/

public section

open IsLocalRing Module Submodule

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra IntegralOrder IsDedekindDomain.HeightOneSpectrum WithZero

open scoped Quaternion

/-- A monic quadratic polynomial `X² - t X + n` of discriminant zero over a finite field has a root
in it. -/
private theorem exists_sub_mul_add_sq_eq_zero {k : Type*} [Field k] [Finite k] {t n : k}
    (h : t ^ 2 = 4 * n) : ∃ r : k, n - r * t + r ^ 2 = 0 := by
  by_cases h2 : ringChar k = 2
  · have := ringChar.of_eq h2
    obtain ⟨r, rfl⟩ := isSquare_of_charTwo' n
    have h4 : (4 : k) = 0 := by linear_combination 2 * CharTwo.two_eq_zero (R := k)
    have ht : t = 0 := by simpa [h4] using h
    exact ⟨r, by linear_combination r ^ 2 * CharTwo.two_eq_zero (R := k) - r * ht⟩
  · have : (2 : k) ≠ 0 := Ring.two_ne_zero h2
    exact ⟨t / 2, by field_simp; linear_combination -h⟩

section Henselian

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianRing R (maximalIdeal R)] [Field K] [Algebra R K] [IsFractionRing R K]
  {c₁ c₂ c₃ : K} [IsDomain ℍ[K,c₁,c₂,c₃]]

/-- If some reduced norm is a uniformizer, the reduced discriminant of the valuation ring lies in
the maximal ideal: otherwise the valuation ring would be its own trace dual. -/
private theorem latticeCubic_integralElements_le
    (hO : IsOrder K (integralElements R K ℍ[K,c₁,c₂,c₃])) {ϖ : R} (hϖ : Irreducible ϖ)
    {y : ℍ[K,c₁,c₂,c₃]} (hy : nrdValuation R c₁ c₂ c₃ y = exp (-1)) :
    latticeCubic (Subalgebra.toSubmodule (integralElements R K ℍ[K,c₁,c₂,c₃])) ≤
      Submodule.map (Algebra.linearMap R K) (maximalIdeal R) := by
  have hvϖ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible K hϖ
  have hϖ0 : algebraMap R K ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
  have hle := latticeCubic_le_one_of_isOrder hO
  intro m hm
  obtain ⟨r, rfl⟩ := mem_one.1 (hle hm)
  refine ⟨r, by_contra fun hr ↦ ?_, rfl⟩
  -- a unit in the reduced discriminant makes the trace discriminant the unit ideal
  have hone : latticeCubic (Subalgebra.toSubmodule (integralElements R K ℍ[K,c₁,c₂,c₃])) = 1 := by
    obtain ⟨u, rfl⟩ := notMem_maximalIdeal.1 hr
    refine le_antisymm hle (Submodule.one_le.2 ?_)
    have := smul_mem _ (↑u⁻¹ : R) hm
    rwa [Algebra.smul_def, ← map_mul, Units.inv_mul, map_one] at this
  have hdual := traceDual_eq_of_latticeDiscr_eq_one (toSubmodule_le_traceDual_of_isOrder hO)
    (by rw [latticeDiscr_eq_latticeCubic_sq_of_isOrder hO, hone, one_pow])
  -- but `ϖ⁻¹ y` lies in the trace dual and is not integral
  have hmem : (algebraMap R K ϖ)⁻¹ • y ∈ traceDual (Subalgebra.toSubmodule
      (integralElements R K ℍ[K,c₁,c₂,c₃])) := by
    refine mem_traceDual.2 fun z hz ↦ ?_
    have hz' := mem_integralElements_iff_nrdValuation_le_one.1 hz
    have hyz : nrdValuation R c₁ c₂ c₃ (y * z) < 1 := by
      rw [map_mul, hy]
      exact (mul_le_of_le_one_right' hz').trans_lt (by simp [← exp_zero])
    obtain ⟨s, hs, hsz⟩ :=
      (IsDiscreteValuationRing.mem_map_maximalIdeal_iff_valuation_lt_one K).2
        (valuation_reducedTrace_lt_one hyz)
    rw [hϖ.maximalIdeal_eq] at hs
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    refine ⟨s, ?_⟩
    rw [smul_mul_assoc, map_smul, ← hsz, Algebra.linearMap_apply, map_mul, smul_eq_mul]
    field_simp
  rw [hdual, Subalgebra.mem_toSubmodule, mem_integralElements_iff_nrdValuation_le_one,
    Algebra.smul_def, map_mul, nrdValuation_algebraMap, map_inv₀, hvϖ, hy] at hmem
  revert hmem
  simp [← exp_nsmul, ← exp_add]

variable [Finite (ResidueField R)]

/-- If the reduced characteristic polynomial of an integral element `x` has discriminant zero modulo
the maximal ideal, then `x` is congruent to an element of `R` modulo the elements whose reduced norm
lies in the maximal ideal. -/
private theorem exists_nrdValuation_sub_lt_one
    (hO : IsOrder K (integralElements R K ℍ[K,c₁,c₂,c₃])) {x : ℍ[K,c₁,c₂,c₃]}
    (hx : x ∈ integralElements R K ℍ[K,c₁,c₂,c₃])
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K
      (reducedTrace c₁ c₂ c₃ x ^ 2 - 4 * normForm c₁ c₂ c₃ x) < 1) :
    ∃ r : R, nrdValuation R c₁ c₂ c₃ (x - algebraMap R K r) < 1 := by
  obtain ⟨t, ht⟩ := hO.reducedTrace_mem_range hx
  obtain ⟨n, hn⟩ := hO.normForm_mem_range hx
  rw [← ht, ← hn, ← map_pow, ← map_ofNat (algebraMap R K) 4, ← map_mul, ← map_sub,
    (IsDiscreteValuationRing.maximalIdeal R).valuation_lt_one_iff_mem] at h
  have h' : residue R t ^ 2 = 4 * residue R n := by
    have := (residue_eq_zero_iff _).2 h
    rwa [map_sub, sub_eq_zero, map_pow, map_mul, map_ofNat] at this
  obtain ⟨r, hr⟩ := exists_sub_mul_add_sq_eq_zero h'
  obtain ⟨r, rfl⟩ := residue_surjective r
  refine ⟨r, ?_⟩
  rw [nrdValuation_apply, normForm_sub_coe, ← ht, ← hn, ← map_mul, ← map_sub, ← map_pow,
    ← map_add, (IsDiscreteValuationRing.maximalIdeal R).valuation_lt_one_iff_mem]
  exact (residue_eq_zero_iff _).1 (by simpa using hr)

/-- If the reduced characteristic polynomials of the integral elements all have discriminant zero
modulo the maximal ideal, and `y` has a uniformizer as reduced norm, then the valuation ring `O` is
`R + y O`. -/
private theorem exists_eq_algebraMap_add_mul
    (hO : IsOrder K (integralElements R K ℍ[K,c₁,c₂,c₃])) {y : ℍ[K,c₁,c₂,c₃]}
    (hy : nrdValuation R c₁ c₂ c₃ y = exp (-1))
    (hcon : ∀ x ∈ integralElements R K ℍ[K,c₁,c₂,c₃],
      (IsDiscreteValuationRing.maximalIdeal R).valuation K
        (reducedTrace c₁ c₂ c₃ x ^ 2 - 4 * normForm c₁ c₂ c₃ x) ≠ 1)
    {x : ℍ[K,c₁,c₂,c₃]} (hx : x ∈ integralElements R K ℍ[K,c₁,c₂,c₃]) :
    ∃ r : R, ∃ x' ∈ integralElements R K ℍ[K,c₁,c₂,c₃], x = algebraMap R K r + y * x' := by
  have hle : (IsDiscreteValuationRing.maximalIdeal R).valuation K
      (reducedTrace c₁ c₂ c₃ x ^ 2 - 4 * normForm c₁ c₂ c₃ x) ≤ 1 := by
    rw [← IsDiscreteValuationRing.mem_range_algebraMap_iff_valuation_le_one K]
    exact sub_mem (pow_mem (hO.reducedTrace_mem_range hx) 2)
      (mul_mem ⟨4, map_ofNat _ 4⟩ (hO.normForm_mem_range hx))
  obtain ⟨r, hr⟩ := exists_nrdValuation_sub_lt_one hO hx (hle.lt_of_ne (hcon x hx))
  obtain ⟨u, rfl⟩ := FiniteDimensional.isUnit K (x := y) (by
    rintro rfl
    rw [map_zero] at hy
    exact exp_ne_zero hy.symm)
  refine ⟨r, ↑u⁻¹ * (x - algebraMap R K r), ?_, by simp⟩
  rw [mem_integralElements_iff_nrdValuation_le_one, map_mul, map_units_inv, hy]
  exact inv_mul_le_one_of_le₀ (lt_one_iff_le_exp_neg_one.1 hr) zero_le

/-- If some reduced norm is a uniformizer, some integral element has a reduced characteristic
polynomial whose discriminant is a unit. -/
private theorem exists_valuation_sq_sub_eq_one
    (hO : IsOrder K (integralElements R K ℍ[K,c₁,c₂,c₃])) {ϖ : R} (hϖ : Irreducible ϖ)
    {y : ℍ[K,c₁,c₂,c₃]} (hy : nrdValuation R c₁ c₂ c₃ y = exp (-1)) :
    ∃ x ∈ integralElements R K ℍ[K,c₁,c₂,c₃],
      (IsDiscreteValuationRing.maximalIdeal R).valuation K
        (reducedTrace c₁ c₂ c₃ x ^ 2 - 4 * normForm c₁ c₂ c₃ x) = 1 := by
  classical
  by_contra! hcon
  set O := integralElements R K ℍ[K,c₁,c₂,c₃]
  have hvϖ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible K hϖ
  have hϖ0 : algebraMap R K ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
  -- `O = R + y O = R + R y + ϖ O`, and `1` and `y` generate `O` by Nakayama's lemma
  have hle : Subalgebra.toSubmodule O ≤ span R {1, y} := by
    refine le_of_le_smul_of_le_jacobson (I := maximalIdeal R)
      (isOrder_iff_isFullLattice.1 hO).fg (ringJacobson_eq_maximalIdeal R).ge fun x hx ↦ ?_
    obtain ⟨r, x₁, hx₁, rfl⟩ := exists_eq_algebraMap_add_mul hO hy hcon hx
    obtain ⟨s, x₂, hx₂, rfl⟩ := exists_eq_algebraMap_add_mul hO hy hcon hx₁
    have hmem : (algebraMap R K ϖ)⁻¹ • (y * (y * x₂)) ∈ O := by
      rw [mem_integralElements_iff_nrdValuation_le_one] at hx₂ ⊢
      rw [Algebra.smul_def, map_mul, nrdValuation_algebraMap, map_inv₀, hvϖ, map_mul, map_mul, hy,
        ← mul_assoc (exp (-1)), ← mul_assoc]
      simpa [← exp_nsmul, ← exp_add] using hx₂
    have hsplit : (algebraMap R K r : ℍ[K,c₁,c₂,c₃]) + y * (algebraMap R K s + y * x₂) =
        (r • (1 : ℍ[K,c₁,c₂,c₃]) + s • y) + ϖ • ((algebraMap R K ϖ)⁻¹ • (y * (y * x₂))) := by
      rw [← algebraMap_smul K ϖ, smul_smul, mul_inv_cancel₀ hϖ0, one_smul, mul_add, ← add_assoc,
        mul_coe_eq_smul, algebraMap_smul, ← algebraMap_smul K r, ← _root_.QuaternionAlgebra.coe_one,
        smul_coe, mul_one]
    rw [hsplit]
    exact add_mem_sup (add_mem (smul_mem _ _ (subset_span (by simp)))
      (smul_mem _ _ (subset_span (by simp))))
      (smul_mem_smul ((mem_maximalIdeal _).2 hϖ.not_isUnit) hmem)
  -- then `1` and `y` span the algebra, which has dimension `4`
  have htop : span K ({1, y} : Set ℍ[K,c₁,c₂,c₃]) = ⊤ := by
    rw [eq_top_iff, ← hO.span_eq_top, span_le]
    exact fun x hx ↦ span_le_restrictScalars R K _ (hle hx)
  have hrank := (finrank_span_finset_le_card (R := K) ({1, y} : Finset ℍ[K,c₁,c₂,c₃])).trans
    Finset.card_le_two
  rw [Finset.coe_pair, Set.finrank, htop, finrank_top, finrank_eq_four] at hrank
  norm_num at hrank

omit [Finite (ResidueField R)] in
/-- Every nonzero quaternion has a scalar multiple whose reduced norm is a unit or a
uniformizer. -/
private theorem exists_nrdValuation_smul_eq {z : ℍ[K,c₁,c₂,c₃]} (hz : z ≠ 0) :
    ∃ t : K, nrdValuation R c₁ c₂ c₃ (t • z) = 1 ∨
      nrdValuation R c₁ c₂ c₃ (t • z) = exp (-1) := by
  have h0 : nrdValuation R c₁ c₂ c₃ z ≠ 0 := by
    obtain ⟨u, rfl⟩ := FiniteDimensional.isUnit K hz
    exact (u.isUnit.map (nrdValuation R c₁ c₂ c₃)).ne_zero
  have hsmul (t : K) {k : ℤ}
      (ht : (IsDiscreteValuationRing.maximalIdeal R).valuation K t = exp (-k)) :
      nrdValuation R c₁ c₂ c₃ (t • z) = exp (log (nrdValuation R c₁ c₂ c₃ z) - 2 * k) := by
    rw [Algebra.smul_def, map_mul, nrdValuation_algebraMap, ht]
    conv_lhs => rw [← exp_log h0]
    rw [← exp_nsmul, ← exp_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (log (nrdValuation R c₁ c₂ c₃ z))
  · obtain ⟨t, ht⟩ := (IsDiscreteValuationRing.maximalIdeal R).valuation_surjective K (exp (-k))
    exact ⟨t, .inl (by rw [hsmul t ht, hk, sub_self, exp_zero])⟩
  · obtain ⟨t, ht⟩ :=
      (IsDiscreteValuationRing.maximalIdeal R).valuation_surjective K (exp (-(k + 1)))
    exact ⟨t, .inr (by rw [hsmul t ht, hk]; congr 1; ring)⟩

/-- If some reduced norm is a uniformizer, the reduced discriminant of the valuation ring is the
maximal ideal. -/
private theorem latticeCubic_integralElements_of_nrdValuation_eq
    (hO : IsOrder K (integralElements R K ℍ[K,c₁,c₂,c₃])) {ϖ : R} (hϖ : Irreducible ϖ)
    {y : ℍ[K,c₁,c₂,c₃]} (hy : nrdValuation R c₁ c₂ c₃ y = exp (-1)) :
    latticeCubic (Subalgebra.toSubmodule (integralElements R K ℍ[K,c₁,c₂,c₃])) =
      Submodule.map (Algebra.linearMap R K) (maximalIdeal R) := by
  have hle := latticeCubic_integralElements_le hO hϖ hy
  refine le_antisymm hle fun s hs ↦ ?_
  obtain ⟨x, hx, hxu⟩ := exists_valuation_sq_sub_eq_one hO hϖ hy
  have hx0 : reducedTrace c₁ c₂ c₃ x ^ 2 ≠ 4 * normForm c₁ c₂ c₃ x := fun h ↦ by
    rw [h, sub_self, map_zero] at hxu
    exact zero_ne_one hxu
  obtain ⟨w, hw⟩ := exists_lie_ne_zero_of_sq_ne c₁ c₂ c₃ (j_sq_ne_zero_of_isDomain c₁ c₂ c₃) hx0
  obtain ⟨t, ht⟩ := exists_nrdValuation_smul_eq (R := R) hw
  set z := t • ⁅x, w⁆
  have hz : z ∈ integralElements R K ℍ[K,c₁,c₂,c₃] :=
    mem_integralElements_iff_nrdValuation_le_one.2 <|
      ht.elim (·.le) fun h ↦ h.trans_le (by simp [← exp_zero])
  have hlie : ⁅x, z⁆ = t • ⁅x, ⁅x, w⁆⁆ := by
    simp [z, Ring.lie_def, smul_sub, mul_sub, sub_mul]
  -- `m(x, z, x z)` is a unit times the reduced norm of `z`, which is not a unit by `hle`
  have hv : (IsDiscreteValuationRing.maximalIdeal R).valuation K
      (cubicForm c₁ c₂ c₃ x z (x * z)) = nrdValuation R c₁ c₂ c₃ z := by
    rw [cubicForm_apply_mul, hlie, QuadraticMap.map_smul, normForm_lie_lie, Valuation.map_neg,
      nrdValuation_apply, QuadraticMap.map_smul, smul_eq_mul, mul_left_comm, smul_eq_mul, map_mul,
      Valuation.map_sub_swap, hxu, one_mul]
  have hmem := cubicForm_mem_latticeCubic (I := Subalgebra.toSubmodule
    (integralElements R K ℍ[K,c₁,c₂,c₃])) hx hz ((Subalgebra.mem_toSubmodule _).2 (mul_mem hx hz))
  rw [ht.resolve_left fun h ↦ ((IsDiscreteValuationRing.mem_map_maximalIdeal_iff_valuation_lt_one
    K).1 (hle hmem)).ne (hv.trans h)] at hv
  -- so it is a uniformizer, and it divides every element of the maximal ideal
  have hs' := lt_one_iff_le_exp_neg_one.1
    ((IsDiscreteValuationRing.mem_map_maximalIdeal_iff_valuation_lt_one K).1 hs)
  have hm0 : cubicForm c₁ c₂ c₃ x z (x * z) ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hv
    exact exp_ne_zero hv.symm
  obtain ⟨r, hr⟩ := (IsDiscreteValuationRing.mem_range_algebraMap_iff_valuation_le_one K
    (x := s * (cubicForm c₁ c₂ c₃ x z (x * z))⁻¹)).2 <| by
      rw [map_mul, map_inv₀, hv]
      exact mul_inv_le_one_of_le₀ hs' zero_le
  rw [← inv_mul_cancel_right₀ hm0 s, ← hr, ← Algebra.smul_def]
  exact smul_mem _ r hmem

end Henselian

section Complete

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [Field K] [Algebra R K]
  [IsFractionRing R K] {c₁ c₂ c₃ : K} [IsDomain ℍ[K,c₁,c₂,c₃]]

/-- **The reduced discriminant of a local quaternion division algebra.** Over the fraction field of
a complete discrete valuation ring `R` with finite residue field, the valuation ring of a quaternion
division algebra has reduced discriminant the maximal ideal of `R`. -/
theorem latticeCubic_integralElements :
    latticeCubic (Subalgebra.toSubmodule (integralElements R K ℍ[K,c₁,c₂,c₃])) =
      Submodule.map (Algebra.linearMap R K) (maximalIdeal R) := by
  obtain ⟨y, ϖ, hϖ, hy⟩ := ramificationIdx_nrdValuation_eq_two_iff.1
    (ramificationIdx_nrdValuation_eq_two (R := R) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃))
  refine latticeCubic_integralElements_of_nrdValuation_eq (isOrder_integralElements K) hϖ
    (y := y) ?_
  rw [nrdValuation_apply, hy, IsDiscreteValuationRing.valuation_algebraMap_of_irreducible K hϖ]

/-- **The local maximality criterion, division case.** Over the fraction field of a complete
discrete valuation ring `R` with finite residue field, an order of a quaternion division algebra is
maximal exactly when its reduced discriminant is the maximal ideal of `R`. -/
theorem isMaximalOrder_iff_latticeCubic_eq_maximalIdeal {Λ : Subalgebra R ℍ[K,c₁,c₂,c₃]}
    (h : IsOrder K Λ) :
    IsMaximalOrder K Λ ↔ latticeCubic (Subalgebra.toSubmodule Λ) =
      Submodule.map (Algebra.linearMap R K) (maximalIdeal R) := by
  rw [isMaximalOrder_iff_eq_integralElements]
  refine ⟨fun hΛ ↦ hΛ ▸ latticeCubic_integralElements, fun hΛ ↦ ?_⟩
  refine eq_of_le_of_latticeCubic_eq h (isOrder_integralElements K) h.le_integralElements ?_
    (hΛ.trans latticeCubic_integralElements.symm)
  rw [latticeCubic_integralElements, ← Submodule.map_bot (Algebra.linearMap R K)]
  exact (Submodule.map_injective_of_injective (IsFractionRing.injective R K)).ne
    (IsDiscreteValuationRing.not_a_field R)

end Complete

/-- **The maximality criterion in a split algebra, by the reduced discriminant.** Over a principal
ideal domain `R` with fraction field `F`, an order of a quaternion algebra isomorphic to `M₂(F)` is
maximal exactly when its reduced discriminant is the unit ideal. -/
theorem isMaximalOrder_iff_latticeCubic_eq_one {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    [IsPrincipalIdealRing R] [IsFractionRing R F] {c₁ c₂ c₃ : F}
    (e : ℍ[F,c₁,c₂,c₃] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) {Λ : Subalgebra R ℍ[F,c₁,c₂,c₃]}
    (h : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ latticeCubic (Subalgebra.toSubmodule Λ) = 1 := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  rw [isMaximalOrder_iff_latticeDiscr_eq_one e h, latticeDiscr_eq_latticeCubic_sq_of_isOrder h]
  refine ⟨fun hsq ↦ (latticeCubic_le_one_of_isOrder h).antisymm ?_, fun h1 ↦ by rw [h1, one_pow]⟩
  calc (1 : Submodule R F) = latticeCubic (Subalgebra.toSubmodule Λ) *
        latticeCubic (Subalgebra.toSubmodule Λ) := by rw [← sq, hsq]
    _ ≤ latticeCubic (Subalgebra.toSubmodule Λ) * 1 := by
        gcongr
        exact latticeCubic_le_one_of_isOrder h
    _ = _ := mul_one _

end TauCeti.QuaternionAlgebra
