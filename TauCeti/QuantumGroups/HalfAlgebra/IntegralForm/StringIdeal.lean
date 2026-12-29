/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.IntegralForm.Bar
import TauCeti.Algebra.Algebra.Subalgebra.MulAdjoin
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Decomposition
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SimpleRootDecomposition

/-!
# The string ideals of the integral half algebra

Let `f` be Lusztig's half algebra over a field `K`, and let `f_A` be its integral form over
`A = ℤ[v, v⁻¹]`. For a simple root `i`, this file studies the left ideals `∑_{m ≥ n} f_A θᵢ^(m)` of
`f_A`, for `n = 0, 1, 2, …`. They are the filtration of `f_A` by the lengths of `i`-strings, in
which the canonical basis of `f_A` is constructed.

Let `Rᵢ` be the right skew derivative at `θᵢ`. If `vᵢ` is not a root of unity, then every element of
`f_A` is a sum of products `sₘ θᵢ^(m)` with `sₘ ∈ f_A` and `Rᵢ sₘ = 0`. It follows that
`∑_{m ≥ n} f_A θᵢ^(m)` is the intersection of `f_A` with `f θᵢⁿ`, and that modulo the next ideal
its elements are the products `s θᵢ^(n)` with `s ∈ f_A` and `Rᵢ s = 0`.

## Main definitions

* `TauCeti.halfStringIdeal`: the left ideal `∑_{m ≥ n} f_A θᵢ^(m)`.

## Main results

* `TauCeti.isHomogeneous_halfStringIdeal`: it is homogeneous for the multidegree.
* `TauCeti.exists_sum_mul_halfDividedGenerator_eq`: the expansion `x = ∑ sₘ θᵢ^(m)`.
* `TauCeti.mem_halfStringIdeal_iff_exists_eq_mul_pow`: the ideal is `f_A ∩ f θᵢⁿ`.
* `TauCeti.exists_sub_mul_mem_halfStringIdeal_succ`: the elements modulo the next ideal.
* `TauCeti.halfDividedBar_mem_halfStringIdeal_iff`: the ideal is stable under the bar map.
* `TauCeti.mul_halfDividedGenerator_mem_halfStringIdeal`: right multiplication by `θᵢ^(m)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §14.3.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "χ" => cartanBraiding D (laurentParameter K)
local notation "hχ" => cartanBraiding_symm D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "θ" => halfGenerator (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "Rem" => halfRemoveRight (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))

/-- The left ideal `∑_{m ≥ n} f_A θᵢ^(m)` of the integral half `f_A`. -/
noncomputable def halfStringIdeal (i : ι) (n : ℕ) : Ideal (halfDividedForm D K) :=
  Ideal.span (halfDividedGenerator D K i '' Set.Ici n)

theorem halfStringIdeal_def (i : ι) (n : ℕ) :
    halfStringIdeal D K i n = Ideal.span (halfDividedGenerator D K i '' Set.Ici n) := (rfl)

theorem halfDividedGenerator_mem_halfStringIdeal (i : ι) {n m : ℕ} (h : n ≤ m) :
    halfDividedGenerator D K i m ∈ halfStringIdeal D K i n :=
  Ideal.subset_span ⟨m, h, rfl⟩

@[simp]
theorem halfStringIdeal_zero (i : ι) : halfStringIdeal D K i 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 <| by
    simpa using halfDividedGenerator_mem_halfStringIdeal D K i (le_refl 0)

theorem halfStringIdeal_antitone (i : ι) : Antitone (halfStringIdeal D K i) := fun _ _ h ↦
  Ideal.span_mono (Set.image_mono (Set.Ici_subset_Ici.2 h))

/-- The ideal `∑_{m ≥ n} f_A θᵢ^(m)` is homogeneous for the multidegree. -/
theorem isHomogeneous_halfStringIdeal (i : ι) (n : ℕ) :
    (halfStringIdeal D K i n).IsHomogeneous (halfDividedPiece D K) :=
  Ideal.homogeneous_span _ _ <| by
    rintro _ ⟨m, -, rfl⟩
    exact ⟨_, halfDividedGenerator_mem_halfDividedPiece D K i m⟩

variable {D K} {i : ι}

private theorem halfDividedBar_mem_halfStringIdeal {τ : K →+* K}
    (hτ : τ (laurentParameter K) = (laurentParameter K)⁻¹) {n : ℕ} {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) :
    halfDividedBar D hτ x ∈ halfStringIdeal D K i n := by
  suffices h : halfStringIdeal D K i n ≤
      (halfStringIdeal D K i n).comap (halfDividedBar D hτ) from h hx
  rw [halfStringIdeal_def, Ideal.span_le, ← halfStringIdeal_def]
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, halfDividedBar_halfDividedGenerator]
  exact halfDividedGenerator_mem_halfStringIdeal D K i hm

/-- The ideal `∑_{m ≥ n} f_A θᵢ^(m)` is stable under the bar map. -/
@[simp]
theorem halfDividedBar_mem_halfStringIdeal_iff {τ : K →+* K}
    (hτ : τ (laurentParameter K) = (laurentParameter K)⁻¹) {n : ℕ} {x : halfDividedForm D K} :
    halfDividedBar D hτ x ∈ halfStringIdeal D K i n ↔ x ∈ halfStringIdeal D K i n :=
  ⟨fun h ↦ by simpa using halfDividedBar_mem_halfStringIdeal hτ h,
    halfDividedBar_mem_halfStringIdeal hτ⟩

/-- Right multiplication by `θᵢ^(m)` carries `∑_{k ≥ n} f_A θᵢ^(k)` to
`∑_{k ≥ n + m} f_A θᵢ^(k)`. -/
theorem mul_halfDividedGenerator_mem_halfStringIdeal {n : ℕ} {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) (m : ℕ) :
    x * halfDividedGenerator D K i m ∈ halfStringIdeal D K i (n + m) := by
  suffices h : halfStringIdeal D K i n ≤ Submodule.comap (LinearMap.toSpanSingleton
      (halfDividedForm D K) _ (halfDividedGenerator D K i m)) (halfStringIdeal D K i (n + m)) from
    h hx
  rw [halfStringIdeal_def, Ideal.span_le]
  rintro _ ⟨k, hk, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    halfDividedGenerator_mul_halfDividedGenerator]
  exact Submodule.smul_of_tower_mem _ _
    (halfDividedGenerator_mem_halfStringIdeal D K i (Nat.add_le_add_right hk m))

/-- The elements of `∑_{m ≥ n} f_A θᵢ^(m)` are left multiples of `θᵢⁿ` in the half algebra. -/
theorem exists_eq_mul_pow_of_mem_halfStringIdeal {n : ℕ} {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) :
    ∃ u : H, (x : H) = u * halfGenerator _ _ i ^ n := by
  suffices h : halfStringIdeal D K i n ≤
      (Ideal.span {θ i ^ n}).comap (halfDividedForm D K).val.toRingHom by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 (h hx))
    exact ⟨u, hu.symm⟩
  rw [halfStringIdeal_def, Ideal.span_le]
  rintro _ ⟨m, hm, rfl⟩
  refine Ideal.mem_span_singleton'.2
    ⟨(quantumFactorial (v ^ D.symmetrizer i) m)⁻¹ • θ i ^ (m - n), ?_⟩
  rw [smul_mul_assoc, ← pow_add, Nat.sub_add_cancel hm, ← quantumDividedPower_def]
  exact (coe_halfDividedGenerator D K i m).symm

/-- An element of `∑_{m ≥ n} f_A θᵢ^(m)`, for `n ≠ 0`, is zero if it is in the kernel of the right
skew derivative `Rᵢ`. -/
theorem eq_zero_of_mem_halfStringIdeal {n : ℕ} (hn : n ≠ 0) {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) (h : halfRemoveRight _ _ i (x : H) = 0) : x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨u, hu⟩ := exists_eq_mul_pow_of_mem_halfStringIdeal hx
  rw [pow_succ, ← mul_assoc] at hu
  rw [hu] at h
  exact Subtype.ext (hu.trans
    (mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer (mem_halfRemoveRightKer.2 h)))

section Generic

variable (hi : IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))

include hi

/-- Every element of the integral half is a sum `∑ sₘ θᵢ^(m)` with `sₘ` in the integral half and in
the kernel of the right skew derivative `Rᵢ`. -/
theorem exists_sum_mul_halfDividedGenerator_eq (x : halfDividedForm D K) :
    ∃ s : ℕ →₀ halfDividedForm D K, (∀ m, halfRemoveRight _ _ i (s m : H) = 0) ∧
      s.sum (fun m y ↦ y * halfDividedGenerator D K i m) = x := by
  let e := halfDividedFormEquiv D K
  let ρ := e.symm.toAlgHom.comp (Subalgebra.inclusion
    (QuantizedEnvelopingAlgebra.integralFormPositiveRemoveRightKer_le D K i))
  have hρ (y) : QuantizedEnvelopingAlgebra.positiveHalf D v (ρ y) = y := by
    rw [← coe_halfDividedFormEquiv]
    simp [ρ, e]
  obtain ⟨c, hc⟩ :=
    (QuantizedEnvelopingAlgebra.integralFormPositiveDecomposition D K i hi).surjective (e x)
  refine ⟨c.mapRange ρ (map_zero ρ), fun m ↦ ?_, e.injective (Subtype.ext ?_)⟩
  · have h := (c m).property
    rw [← hρ, QuantizedEnvelopingAlgebra.positiveHalf_mem_integralFormPositiveRemoveRightKer_iff]
      at h
    rw [Finsupp.mapRange_apply]
    exact h.2
  · rw [← hc, QuantizedEnvelopingAlgebra.coe_integralFormPositiveDecomposition_apply,
      Finsupp.sum_mapRange_index (by simp), map_finsuppSum, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, Subalgebra.coe_mul, coe_halfDividedFormEquiv_halfDividedGenerator,
      coe_halfDividedFormEquiv, hρ]

/-- If `∑ sₘ θᵢ^(m)` is a left multiple of `θᵢⁿ`, for `sₘ` in the kernel of `Rᵢ`, then `sₘ = 0` for
`m < n`. -/
private theorem eq_zero_of_sum_eq_mul_pow {n : ℕ} {s : ℕ →₀ halfDividedForm D K}
    (hs : ∀ m, Rem i (s m : H) = 0) {u : H}
    (h : ((s.sum fun m y ↦ y * halfDividedGenerator D K i m : halfDividedForm D K) : H) =
      u * θ i ^ n) {m : ℕ} (hm : m < n) : s m = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.exists_sum_mul_pow_eq
    ((halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i).ge (Submodule.mem_top (x := u)))
  let N := (s.support ∪ a.support).sup id + 1
  -- Compare the coefficients of the powers of `θᵢ`.
  let b (k : ℕ) : H := (quantumFactorial (v ^ D.symmetrizer i) k)⁻¹ • (s k : H) -
    if n ≤ k then (a (k - n) : H) else 0
  have hb (k : ℕ) : Rem i (b k) = 0 := by
    have h' := mem_halfRemoveRightKer.1 (a (k - n)).property
    by_cases hk : n ≤ k <;> simp [b, hk, hs, h']
  have hsum : ∑ k ∈ range (n + N), b k * θ i ^ k = 0 := by
    have h1 : ((s.sum fun m y ↦ y * halfDividedGenerator D K i m : halfDividedForm D K) : H) =
        ∑ k ∈ range (n + N), (quantumFactorial (v ^ D.symmetrizer i) k)⁻¹ • (s k : H) *
          θ i ^ k := by
      rw [Finsupp.sum_of_support_subset s ((subset_union_left.trans (subset_range_sup_succ _)).trans
        (range_subset_range.2 (Nat.le_add_left _ _))) _ (by simp), AddSubmonoidClass.coe_finsetSum]
      exact sum_congr rfl fun k _ ↦ by simp [quantumDividedPower_def]
    have h2 : (a.sum fun k t ↦ (t : H) * θ i ^ k) * θ i ^ n =
        ∑ k ∈ range (n + N), (if n ≤ k then (a (k - n) : H) else 0) * θ i ^ k := by
      have h3 : ∑ k ∈ range n, (if n ≤ k then (a (k - n) : H) else 0) * θ i ^ k = 0 :=
        sum_eq_zero fun k hk ↦ by rw [ite_eq_right (mem_range.1 hk).not_ge, zero_mul]
      rw [Finsupp.sum_of_support_subset a (subset_union_right.trans
        (subset_range_sup_succ _)) _ (by simp), sum_range_add _ n N, h3, zero_add, sum_mul]
      exact sum_congr rfl fun k _ ↦ by simp [mul_assoc, ← pow_add, add_comm]
    simp only [b, sub_mul, sum_sub_distrib]
    rw [← h1, ← h2, h, sub_self]
  have h0 := eq_zero_of_sum_mul_halfGenerator_pow_eq_zero
    (fun n ↦ (IsRegular.of_ne_zero (geom_sum_cartanBraiding_self_ne_zero hi n)).left) hb hsum
    (n := m) (by omega)
  simp only [b, hm.not_ge, ite_false, sub_zero] at h0
  exact Subtype.ext ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero (quantumFactorial_ne_zero hi m)))

/-- **The string ideals are cut out by the powers of `θᵢ`.** If `vᵢ` is not a root of unity, then
`∑_{m ≥ n} f_A θᵢ^(m)` is the intersection of `f_A` with `f θᵢⁿ`. -/
theorem mem_halfStringIdeal_iff_exists_eq_mul_pow {n : ℕ} {x : halfDividedForm D K} :
    x ∈ halfStringIdeal D K i n ↔ ∃ u : H, (x : H) = u * halfGenerator _ _ i ^ n := by
  refine ⟨exists_eq_mul_pow_of_mem_halfStringIdeal, fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_sum_mul_halfDividedGenerator_eq hi x
  refine sum_mem fun m hm ↦ Ideal.mul_mem_left _ _
    (halfDividedGenerator_mem_halfStringIdeal D K i (not_lt.1 fun h ↦ ?_))
  exact Finsupp.mem_support_iff.1 hm (eq_zero_of_sum_eq_mul_pow hi hs hu h)

/-- Every element of `∑_{m ≥ n} f_A θᵢ^(m)` is congruent to a product `s θᵢ^(n)` modulo
`∑_{m ≥ n + 1} f_A θᵢ^(m)`, with `s` in `f_A` and in the kernel of `Rᵢ`. -/
theorem exists_sub_mul_mem_halfStringIdeal_succ {n : ℕ} {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) : ∃ s : halfDividedForm D K,
      halfRemoveRight _ _ i (s : H) = 0 ∧
        x - s * halfDividedGenerator D K i n ∈ halfStringIdeal D K i (n + 1) := by
  obtain ⟨u, hu⟩ := exists_eq_mul_pow_of_mem_halfStringIdeal hx
  obtain ⟨s, hs, rfl⟩ := exists_sum_mul_halfDividedGenerator_eq hi x
  refine ⟨s n, hs n, ?_⟩
  rw [← Finsupp.add_sum_erase' s n (fun m y ↦ y * halfDividedGenerator D K i m) (by simp),
    add_sub_cancel_left]
  refine sum_mem fun m hm ↦ Ideal.mul_mem_left _ _
    (halfDividedGenerator_mem_halfStringIdeal D K i (Nat.succ_le_of_lt (not_le.1 fun h ↦ ?_)))
  rw [Finsupp.support_erase, mem_erase, Finsupp.mem_support_iff] at hm
  exact hm.2 (eq_zero_of_sum_eq_mul_pow hi hs hu (lt_of_le_of_ne h hm.1))

end Generic

end TauCeti
