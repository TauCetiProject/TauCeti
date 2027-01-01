/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.IntegralForm.Bar
import TauCeti.Algebra.Algebra.Subalgebra.MulAdjoin
import TauCeti.QuantumGroups.HalfAlgebra.DividedPower
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SkewDerivative

/-!
# The string ideals of the integral half algebra

Let `f` be Lusztig's half algebra over a field `K`, and let `f_A` be its integral form over
`A = ℤ[v, v⁻¹]`. For a simple root `i`, this file studies the left ideals `∑_{m ≥ n} f_A θᵢ^(m)` of
`f_A`, for `n = 0, 1, 2, …`. They are the filtration of `f_A` by the lengths of `i`-strings.
At a generic parameter, for instance for `K = ℚ(v)`, this filtration is used to construct the
canonical basis of `f_A`. That application is not in this file, and the results below hold at every
parameter.

Let `Rᵢ` be the right skew derivative at `θᵢ`. Every element of `f_A` is a sum of products
`sₘ θᵢ^(m)` with `sₘ ∈ f_A` and `Rᵢ sₘ = 0`, and only `m ≥ n` are needed for an element of `f θᵢⁿ`.
It follows that `∑_{m ≥ n} f_A θᵢ^(m)` is the intersection of `f_A` with `f θᵢⁿ`, and that modulo
the next ideal its elements are the products `s θᵢ^(n)` with `s ∈ f_A` and `Rᵢ s = 0`. All of this
holds for every value of `v`: if `[m]! = 0` in the parameter `vᵢ`, then either `θᵢ^m = 0`, or
`vᵢ = vᵢ⁻¹` and `Rᵢ` is zero on `f_A`.

The expansion extends `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveDecomposition`, which
is for the image `U_A⁺` of `f_A` and assumes that `vᵢ` is not a root of unity, and its proof follows
the one given there. What is added is the case that `vᵢ` is a root of unity. If `vᵢ ≠ vᵢ⁻¹`, the
terms with `[m]! = 0` are left out, since `θᵢ^m = 0`, and the coefficients of the others are
integral as before. If `vᵢ = vᵢ⁻¹`, then `Rᵢ x = 0` for every `x ∈ f_A`, and `x` is its own
expansion. The coefficients are not unique in general, and only their existence is stated.

## Main definitions

* `TauCeti.halfStringIdeal`: the left ideal `∑_{m ≥ n} f_A θᵢ^(m)`.

## Main results

* `TauCeti.isHomogeneous_halfStringIdeal`: it is homogeneous for the multidegree.
* `TauCeti.exists_sum_mul_halfDividedGenerator_eq`: the expansion `x = ∑ sₘ θᵢ^(m)`, and
  `TauCeti.exists_sum_mul_halfDividedGenerator_eq_of_eq_mul_pow`: over `m ≥ n` if `x ∈ f θᵢⁿ`.
* `TauCeti.exists_sum_mul_halfDividedGenerator_eq_of_mem_halfDividedPiece`: the expansion of a
  homogeneous element of the ideal, with homogeneous coefficients.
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

/-- An element of `f θᵢⁿ`, for `n ≠ 0`, is zero if it is in the kernel of `Rᵢ`. -/
private theorem mul_pow_eq_zero_of_halfRemoveRight_eq_zero {n : ℕ} (hn : n ≠ 0) {u : H}
    (h : Rem i (u * θ i ^ n) = 0) : u * θ i ^ n = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, ← mul_assoc] at h ⊢
  exact mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer (mem_halfRemoveRightKer.2 h)

/-- An element of `∑_{m ≥ n} f_A θᵢ^(m)`, for `n ≠ 0`, is zero if it is in the kernel of the right
skew derivative `Rᵢ`. -/
theorem eq_zero_of_mem_halfStringIdeal {n : ℕ} (hn : n ≠ 0) {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) (h : halfRemoveRight _ _ i (x : H) = 0) : x = 0 := by
  obtain ⟨u, hu⟩ := exists_eq_mul_pow_of_mem_halfStringIdeal hx
  exact Subtype.ext (hu.trans (mul_pow_eq_zero_of_halfRemoveRight_eq_zero hn (hu ▸ h)))

/-- If `vᵢ = vᵢ⁻¹`, then `Rᵢ` is zero on the integral half. -/
private theorem halfRemoveRight_eq_zero_of_sub_inv_eq_zero
    (hi : v ^ D.symmetrizer i - (v ^ D.symmetrizer i)⁻¹ = 0) {x : H}
    (hx : x ∈ halfDividedForm D K) : Rem i x = 0 := by
  suffices h : halfDividedForm D K ≤ (halfRemoveRightKer χ hχ i).restrictScalars ℤ[T;T⁻¹] from
    mem_halfRemoveRightKer.1 (h hx)
  rw [halfDividedForm_def]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨j, n⟩, rfl⟩
  rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
  dsimp only
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero
        (by_contra fun h ↦ sub_inv_ne_zero_of_quantumFactorial_ne_zero hn h hi)]
      exact zero_mem _
  · exact mem_halfRemoveRightKer.2 (halfRemoveRight_quantumDividedPower_of_ne χ hχ hij _ n)

/-- An element `u θᵢⁿ` of the half algebra is a sum `∑ cₖ θᵢ^(k)` over the `k` in `[n, M]`, with
`cₖ` in the kernel of `Rᵢ` and `[M]! ≠ 0`, if `vᵢ ≠ vᵢ⁻¹`. The proof follows that of
`QuantizedEnvelopingAlgebra.integralFormPositiveDecomposition`, without the terms with
`[k]! = 0`. -/
private theorem exists_sum_range_eq_mul_pow
    (ht : v ^ D.symmetrizer i - (v ^ D.symmetrizer i)⁻¹ ≠ 0) (u : H) (n : ℕ) :
    ∃ (M : ℕ) (c : ℕ → H), quantumFactorial (v ^ D.symmetrizer i) M ≠ 0 ∧
      (∀ k, Rem i (c k) = 0) ∧ (∀ k < n, c k = 0) ∧ (∀ k, M < k → c k = 0) ∧
      ∑ k ∈ range (M + 1), c k * quantumDividedPower (v ^ D.symmetrizer i) (θ i) k =
        u * θ i ^ n := by
  classical
  obtain ⟨a, rfl⟩ := Submodule.exists_sum_mul_pow_eq
    ((halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i).ge (Submodule.mem_top (x := u)))
  let N := a.support.sup id
  let P (m : ℕ) : Prop := quantumFactorial (v ^ D.symmetrizer i) m ≠ 0
  let M := Nat.findGreatest P (n + N)
  let c (k : ℕ) : H :=
    if n ≤ k then quantumFactorial (v ^ D.symmetrizer i) k • (a (k - n) : H) else 0
  have hlt (k : ℕ) (hk : k < n) : c k = 0 := by simp only [c, hk.not_ge, ite_false]
  have hgt (k : ℕ) (hk : M < k) : c k = 0 := by
    by_cases hkN : k ≤ n + N
    · have h0 := not_not.1 (Nat.findGreatest_is_greatest (P := P) hk hkN)
      simp only [c, h0, zero_smul, ite_self]
    · have h0 : a (k - n) = 0 := Finsupp.notMem_support_iff.1 fun h ↦ by
        have : k - n ≤ N := le_sup (f := id) h
        omega
      simp only [c, h0, ZeroMemClass.coe_zero, smul_zero, ite_self]
  refine ⟨M, c, Nat.findGreatest_spec (P := P) (Nat.zero_le _) (by simp [P]), fun k ↦ ?_, hlt, hgt,
    ?_⟩
  · have h := mem_halfRemoveRightKer.1 (a (k - n)).property
    by_cases hk : n ≤ k <;> simp [c, hk, h]
  have hM : M ≤ n + N := Nat.findGreatest_le _
  rw [Finsupp.sum_of_support_subset a (subset_range_sup_succ _) _ (by simp), sum_mul,
    sum_subset (range_subset_range.2 (by omega : M + 1 ≤ n + (N + 1))) fun k _ hk ↦ by
      rw [hgt k (by simpa using hk), zero_mul], sum_range_add _ n (N + 1),
    sum_eq_zero fun k hk ↦ by rw [hlt k (mem_range.1 hk), zero_mul], zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [c, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  rw [mul_assoc, ← pow_add, add_comm k n]
  by_cases hk : quantumFactorial (v ^ D.symmetrizer i) (n + k) = 0
  · rw [hk, zero_smul, zero_mul, halfGenerator_pow_eq_zero_of_quantumFactorial_eq_zero _ _ ht
      (cartanBraiding_self D v i) hk, mul_zero]
  · rw [smul_mul_assoc, ← mul_smul_comm, quantumFactorial_smul_quantumDividedPower hk]

/-- If an element of the integral half is a left multiple of `θᵢⁿ` in the half algebra, then it is a
sum `∑ sₘ θᵢ^(m)` over `m ≥ n`, with `sₘ` in the integral half and in the kernel of the right skew
derivative `Rᵢ`. -/
theorem exists_sum_mul_halfDividedGenerator_eq_of_eq_mul_pow {n : ℕ} {x : halfDividedForm D K}
    {u : H} (hu : (x : H) = u * halfGenerator _ _ i ^ n) :
    ∃ s : ℕ →₀ halfDividedForm D K, (∀ m, halfRemoveRight _ _ i (s m : H) = 0) ∧
      (∀ m < n, s m = 0) ∧ s.sum (fun m y ↦ y * halfDividedGenerator D K i m) = x := by
  by_cases ht : v ^ D.symmetrizer i - (v ^ D.symmetrizer i)⁻¹ = 0
  · -- Here `Rᵢ x = 0`, so `x = 0` if `n ≠ 0`.
    have hx := halfRemoveRight_eq_zero_of_sub_inv_eq_zero ht x.property
    cases n with
    | zero =>
      refine ⟨Finsupp.single 0 x, fun m ↦ ?_, fun m hm ↦ absurd hm m.not_lt_zero, by simp⟩
      rcases eq_or_ne m 0 with rfl | hm
      · simpa using hx
      · simp [hm]
    | succ n =>
      refine ⟨0, by simp, by simp, Subtype.ext ?_⟩
      rw [hu, mul_pow_eq_zero_of_halfRemoveRight_eq_zero n.succ_ne_zero (hu ▸ hx)]
      simp
  · obtain ⟨M, c, hM, hc, hlt, hgt, hsum⟩ := exists_sum_range_eq_mul_pow ht u n
    have hcA (k : ℕ) : c k ∈ halfDividedForm D K := by
      by_cases hk : k < M + 1
      · refine positiveHalf_mem_integralFormPositive_iff_mem_halfDividedForm.1
          (QuantizedEnvelopingAlgebra.positiveHalf_mem_integralFormPositive_of_sum_mul_mem i
            (N := M + 1) hM (fun k _ ↦ hc k) ?_ hk)
        rw [hsum, ← hu]
        exact positiveHalf_mem_integralFormPositive_iff_mem_halfDividedForm.2 x.property
      · rw [hgt k (by omega)]
        exact zero_mem _
    refine ⟨Finsupp.onFinset (range (M + 1)) (fun k ↦ ⟨c k, hcA k⟩) fun k hk ↦ ?_, hc,
      fun m hm ↦ Subtype.ext (hlt m hm), Subtype.ext ?_⟩
    · by_contra h
      exact hk (Subtype.ext (hgt k (by simpa using h)))
    · rw [Finsupp.onFinset_sum _ (by simp), AddSubmonoidClass.coe_finsetSum, hu, ← hsum]
      exact sum_congr rfl fun k _ ↦ by rw [Subalgebra.coe_mul, coe_halfDividedGenerator]

/-- Every element of the integral half is a sum `∑ sₘ θᵢ^(m)` with `sₘ` in the integral half and in
the kernel of the right skew derivative `Rᵢ`. -/
theorem exists_sum_mul_halfDividedGenerator_eq (i : ι) (x : halfDividedForm D K) :
    ∃ s : ℕ →₀ halfDividedForm D K, (∀ m, halfRemoveRight _ _ i (s m : H) = 0) ∧
      s.sum (fun m y ↦ y * halfDividedGenerator D K i m) = x := by
  obtain ⟨s, hs, -, h⟩ := exists_sum_mul_halfDividedGenerator_eq_of_eq_mul_pow (i := i) (n := 0)
    (x := x) (by rw [pow_zero, mul_one])
  exact ⟨s, hs, h⟩

/-- **The string ideals are cut out by the powers of `θᵢ`.** The ideal `∑_{m ≥ n} f_A θᵢ^(m)` is the
intersection of `f_A` with `f θᵢⁿ`. -/
theorem mem_halfStringIdeal_iff_exists_eq_mul_pow {n : ℕ} {x : halfDividedForm D K} :
    x ∈ halfStringIdeal D K i n ↔ ∃ u : H, (x : H) = u * halfGenerator _ _ i ^ n := by
  refine ⟨exists_eq_mul_pow_of_mem_halfStringIdeal, fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨s, -, hlt, rfl⟩ := exists_sum_mul_halfDividedGenerator_eq_of_eq_mul_pow hu
  exact sum_mem fun m hm ↦ Ideal.mul_mem_left _ _ (halfDividedGenerator_mem_halfStringIdeal D K i
    (not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hm (hlt m h)))

/-- **Homogeneous expansions.** An element `x` of degree `ν` of the ideal `∑_{m ≥ n} f_A θᵢ^(m)` is
a sum `∑ sₘ θᵢ^(m)` over `n ≤ m ≤ νᵢ`, with `sₘ` in `f_A`, in the kernel of `Rᵢ` and of degree
`ν - m αᵢ`. -/
theorem exists_sum_mul_halfDividedGenerator_eq_of_mem_halfDividedPiece {n : ℕ} {ν : ι →₀ ℕ}
    {x : halfDividedForm D K} (hx : x ∈ halfStringIdeal D K i n) (hν : x ∈ halfDividedPiece D K ν) :
    ∃ s : ℕ →₀ halfDividedForm D K, (∀ m, halfRemoveRight _ _ i (s m : H) = 0) ∧
      (∀ m, s m ∈ halfDividedPiece D K (ν - Finsupp.single i m)) ∧
      (∀ m ∈ s.support, n ≤ m ∧ m ≤ ν i) ∧
      s.sum (fun m y ↦ y * halfDividedGenerator D K i m) = x := by
  classical
  obtain ⟨u, hu⟩ := exists_eq_mul_pow_of_mem_halfStringIdeal hx
  obtain ⟨s, hs, hlt, hsum⟩ := exists_sum_mul_halfDividedGenerator_eq_of_eq_mul_pow hu
  -- Take the components of degree `ν - m αᵢ` of the coefficients `sₘ` with `m ≤ νᵢ`.
  let c (m : ℕ) : halfDividedForm D K := if m ≤ ν i then
    DirectSum.decompose (halfDividedPiece D K) (s m) (ν - Finsupp.single i m) else 0
  have hc (m : ℕ) (hm : s m = 0) : c m = 0 := by simp [c, hm]
  have hmem (m : ℕ) : halfDividedGenerator D K i m ∈ halfDividedPiece D K (Finsupp.single i m) := by
    simpa using halfDividedGenerator_mem_halfDividedPiece D K i m
  refine ⟨Finsupp.onFinset s.support c fun m hm ↦ Finsupp.mem_support_iff.2 (mt (hc m) hm),
    fun m ↦ ?_, fun m ↦ ?_, fun m hm ↦ ?_, ?_⟩
  · rw [Finsupp.onFinset_apply]
    by_cases hm : m ≤ ν i
    · simp only [c, hm, ite_true]
      rw [Subalgebra.coe_decompose_grading]
      exact mem_halfRemoveRightKer.1
        (decompose_mem_halfRemoveRightKer (mem_halfRemoveRightKer.2 (hs m)) _)
    · simp [c, hm]
  · rw [Finsupp.onFinset_apply]
    by_cases hm : m ≤ ν i
    · simp only [c, hm, ite_true]
      exact SetLike.coe_mem _
    · simp [c, hm]
  · rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hm
    exact ⟨not_lt.1 fun h ↦ hm (hc m (hlt m h)), not_lt.1 fun h ↦ hm (by simp [c, h.not_ge])⟩
  · have h := congrArg (GradedRing.proj (halfDividedPiece D K) ν) hsum
    rw [Finsupp.sum, map_sum, GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hν] at h
    rw [Finsupp.onFinset_sum _ (by simp), ← h]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem _ _ (hmem m)]
    by_cases hm : m ≤ ν i <;> simp [c, hm, Finsupp.single_le_iff]

/-- Every element of `∑_{m ≥ n} f_A θᵢ^(m)` is congruent to a product `s θᵢ^(n)` modulo
`∑_{m ≥ n + 1} f_A θᵢ^(m)`, with `s` in `f_A` and in the kernel of `Rᵢ`. -/
theorem exists_sub_mul_mem_halfStringIdeal_succ {n : ℕ} {x : halfDividedForm D K}
    (hx : x ∈ halfStringIdeal D K i n) : ∃ s : halfDividedForm D K,
      halfRemoveRight _ _ i (s : H) = 0 ∧
        x - s * halfDividedGenerator D K i n ∈ halfStringIdeal D K i (n + 1) := by
  obtain ⟨u, hu⟩ := exists_eq_mul_pow_of_mem_halfStringIdeal hx
  obtain ⟨s, hs, hlt, rfl⟩ := exists_sum_mul_halfDividedGenerator_eq_of_eq_mul_pow hu
  refine ⟨s n, hs n, ?_⟩
  rw [← Finsupp.add_sum_erase' s n (fun m y ↦ y * halfDividedGenerator D K i m) (by simp),
    add_sub_cancel_left]
  refine sum_mem fun m hm ↦ Ideal.mul_mem_left _ _
    (halfDividedGenerator_mem_halfStringIdeal D K i (Nat.succ_le_of_lt (not_le.1 fun h ↦ ?_)))
  rw [Finsupp.support_erase, mem_erase, Finsupp.mem_support_iff] at hm
  exact hm.2 (hlt m (lt_of_le_of_ne h hm.1))

end TauCeti
