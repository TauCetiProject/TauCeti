/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.DividedPower
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# Weight spaces of type-1 modules related by a simple reflection

Let `M` be a module over the specialized integral form `U_k`, over a field `k` and at an arbitrary
`q ∈ kˣ`, with a family of subspaces `M_μ` satisfying the type-1 weight laws
(`SatisfiesWeightLaws`), for instance a type-1 module with its weight spaces. Suppose that for one
`i` the divided powers `Eᵢ^(r)` and `Fᵢ^(r)` act locally nilpotently: each vector of `M` is killed
by all of them for large `r`. For every weight `μ` this file constructs an isomorphism
`M_μ ≃ M_(sᵢμ)`. With `qᵢ = q^(dᵢ)` and `n = ⟨μ, hᵢ⟩` it is
* `x ↦ ∑_c (-qᵢ)^(n+c) Fᵢ^(n+c) Eᵢ^(c) x` if `n ≥ 0`,
* `x ↦ ∑_c (-qᵢ)^c Eᵢ^(-n+c) Fᵢ^(c) x` if `n ≤ 0`,

and its inverse is given by the same sums with `Eᵢ` and `Fᵢ` exchanged and `qᵢ` replaced by `qᵢ⁻¹`.
That the two are inverse to each other is an identity in the coefficients of
`Fᵢ^(r) Eᵢ^(r)`, which follows from the commutation formulas on weight spaces, the signed quantum
Vandermonde convolution and the alternating `q`-binomial sum. It uses no genericity of `q`, so roots
of unity are included.

No compatibility with the braid group action is proved here: neither that these isomorphisms
intertwine the action of `U_k` with a braid automorphism of `U_k`, nor that they satisfy braid
relations for different `i`. The powers of `-qᵢ` are chosen with Lusztig's operator `Tᵢ` in mind,
which for generic `q` is `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator`; the comparison
with it is not proved here either.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.reflectionEquiv`: the isomorphism
  `M_μ ≃ M_(sᵢμ)`.

## Main results

* `SatisfiesWeightLaws.reflectionEquiv_apply_of_eq_natCast`,
  `SatisfiesWeightLaws.reflectionEquiv_apply_of_eq_neg_natCast`: the two formulas above.
* `SatisfiesWeightLaws.reflectionEquiv_symm_apply_of_eq_natCast`,
  `SatisfiesWeightLaws.reflectionEquiv_symm_apply_of_eq_neg_natCast`: the formulas for the inverse.
* `SatisfiesWeightLaws.map_reflectionEquiv`: the isomorphisms commute with `U_k`-linear maps.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 5.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti

section Coefficients

variable {k : Type*} [Field k]

/-- The sum over `d` in the coefficient of `Fᵢ^(r) Eᵢ^(r)`. -/
private theorem sum_quantumBinomial_mul (u : kˣ) (N : ℕ) {r B : ℕ} (hr : r < B) :
    ∑ d ∈ range B, (-1 : k) ^ d * (u : k) ^ (-(d : ℤ)) * quantumBinomial (u : k) (N + d) d *
        (if d ≤ r then quantumBinomial (u : k) N (r - d) else 0) =
      (-1) ^ r * (u : k) ^ (-((N + 1 : ℤ) * r)) := by
  have hu : (u : k) ≠ 0 := u.ne_zero
  have h := congrArg (laurentEval (R := ℤ) u)
    (signedLaurentQuantumBinomial_add_left_eq (-((N : ℤ) + 1)) N r)
  rw [show -((N : ℤ) + 1) + N = -1 by ring, signedLaurentQuantumBinomial_neg_one, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have h' : (-1 : k) ^ r = ∑ d ∈ range (r + 1), (u : k) ^ ((N + 1 : ℤ) * r - d) *
      ((-1) ^ d * quantumBinomial (u : k) (N + d) d) * quantumBinomial (u : k) N (r - d) := by
    simp only [map_pow, map_neg, map_one] at h
    rw [h]
    refine sum_congr rfl fun d hd => ?_
    have hdr : d ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hd)
    rw [signedLaurentQuantumBinomial_neg_succ, signedLaurentQuantumBinomial_natCast]
    simp only [map_mul, map_pow, map_neg, map_one, laurentEval_T,
      laurentEval_laurentQuantumBinomial, Units.val_zpow_eq_zpow_val]
    congr 3
    rw [Nat.cast_sub hdr]
    ring
  rw [h', sum_mul, ← sum_filter_add_sum_filter_not (range B) (· ≤ r),
    sum_eq_zero (s := (range B).filter (¬ · ≤ r)) (fun d hd => by
      rw [ite_eq_right (mem_filter.mp hd).2, mul_zero]), add_zero]
  refine sum_congr (by ext d; simp only [mem_filter, mem_range]; omega) fun d hd => ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega), show -(d : ℤ) = ((N + 1 : ℤ) * r - d) + (-((N + 1 : ℤ) * r)) by ring,
    zpow_add₀ hu]
  ring

/-- The coefficient of `Fᵢ^(r) Eᵢ^(r)` in the composite of the two reflection operators. -/
private theorem sum_sum_quantumBinomial_mul (u : kˣ) (n : ℕ) {r B : ℕ} (hr : r < B) :
    ∑ c ∈ range B, ∑ d ∈ range B, (-1 : k) ^ c * (u : k) ^ (c : ℤ) *
        ((-1 : k) ^ d * (u : k) ^ (-(d : ℤ)) * quantumBinomial (u : k) (n + c + d) d *
          (if d ≤ r then quantumBinomial (u : k) (n + c) (r - d) else 0)) *
        (if c ≤ r then quantumBinomial (u : k) r c else 0) = if r = 0 then 1 else 0 := by
  have hu : (u : k) ≠ 0 := u.ne_zero
  simp only [← sum_mul, ← mul_sum, sum_quantumBinomial_mul u _ hr]
  rw [← sum_filter_add_sum_filter_not (range B) (· ≤ r),
    sum_eq_zero (s := (range B).filter (¬ · ≤ r)) (fun c hc => by
      rw [ite_eq_right (mem_filter.mp hc).2, mul_zero]), add_zero,
    show (range B).filter (· ≤ r) = range (r + 1) by
      ext c; simp only [mem_filter, mem_range]; omega]
  trans (-1) ^ r * (u : k) ^ (-((n + 1 : ℤ) * r)) *
    ∑ c ∈ range (r + 1), (-1 : k) ^ c * (u : k) ^ ((c : ℤ) * (1 - (r : ℤ))) *
      quantumBinomial (u : k) r c
  · rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [mem_range] at hc
    have : (u : k) ^ (c : ℤ) * (u : k) ^ (-(((n + c : ℕ) + 1 : ℤ) * r)) =
        (u : k) ^ (-((n + 1 : ℤ) * r)) * (u : k) ^ ((c : ℤ) * (1 - (r : ℤ))) := by
      rw [← zpow_add₀ hu, ← zpow_add₀ hu]
      congr 1
      push_cast
      ring
    rw [ite_eq_left (by omega)]
    linear_combination (-1 : k) ^ c * (-1) ^ r * quantumBinomial (u : k) r c * this
  · split_ifs with h0
    · subst h0; simp
    · rw [sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial hu h0, mul_zero]

end Coefficients

section Operators

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `∑_c (-1)^c u^c f^(n+c) e^(c)`, truncated at `B`. -/
private noncomputable def reflectionOp (u : kˣ) (n B : ℕ) (f e : ℕ → V →ₗ[k] V) : V →ₗ[k] V :=
  ∑ c ∈ range B, ((-1 : k) ^ c * (u : k) ^ (c : ℤ)) • (f (n + c) ∘ₗ e c)

private theorem reflectionOp_apply (u : kˣ) (n B : ℕ) (f e : ℕ → V →ₗ[k] V) (x : V) :
    reflectionOp u n B f e x =
      ∑ c ∈ range B, ((-1 : k) ^ c * (u : k) ^ (c : ℤ)) • f (n + c) (e c x) := by
  simp [reflectionOp, LinearMap.sum_apply]

/-- The commutation formula of `reflectionOp_reflectionOp`, reindexed by the exponent `r` of
`f^(r) e^(r) x`. -/
private theorem e_f_e_apply (u : kˣ) (n B : ℕ) (f e : ℕ → V →ₗ[k] V) (x : V)
    (hB : ∀ r, B ≤ r → e r x = 0)
    (hee : ∀ a b, e a (e b x) = quantumBinomial (u : k) (a + b) a • e (a + b) x)
    (hef : ∀ c d, e (n + d) (f (n + c + d) (e c x)) = ∑ t ∈ range (n + d + 1),
      quantumBinomial (u : k) (n + c) t • f (n + c + d - t) (e (n + d - t) (e c x))) (c d : ℕ) :
    e (n + d) (f (n + c + d) (e c x)) = ∑ r ∈ range B,
      ((if d ≤ r then quantumBinomial (u : k) (n + c) (r - d) else 0) *
        (if c ≤ r then quantumBinomial (u : k) r c else 0)) • f r (e r x) := by
  rw [hef, ← sum_filter_of_ne (p := fun t => n + c + d - t < B ∧ t ≤ n + c),
    ← sum_filter_of_ne (s := range B) (p := fun r => c ≤ r ∧ d ≤ r ∧ r ≤ n + c + d)]
  · refine sum_nbij' (n + c + d - ·) (n + c + d - ·) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_filter, mem_range]
    · intro t ht; omega
    · intro r hr; omega
    · intro t ht; omega
    · intro r hr; omega
    · rintro t ⟨ht, _, htc⟩
      have h1 : n + d - t + c = n + c + d - t := by omega
      have h2 : n + c + d - t - d = n + c - t := by omega
      have h3 : n + d - t = n + c + d - t - c := by omega
      rw [hee, h1, map_smul, smul_smul, ite_eq_left (by omega), ite_eq_left (by omega), h2,
        quantumBinomial_symm _ htc, h3, quantumBinomial_symm _ (by omega)]
  · intro r _ hr
    by_contra hcon
    refine hr ?_
    by_cases hc : c ≤ r
    · by_cases hd : d ≤ r
      · rw [ite_eq_left hd, quantumBinomial_eq_zero_of_lt _ (by omega), zero_mul, zero_smul]
      · rw [ite_eq_right hd, zero_mul, zero_smul]
    · rw [ite_eq_right hc, mul_zero, zero_smul]
  · intro t ht htne
    rw [mem_range] at ht
    by_contra hcon
    refine htne ?_
    by_cases htc : t ≤ n + c
    · rw [hee, hB _ (by omega), smul_zero, map_zero, smul_zero]
    · rw [quantumBinomial_eq_zero_of_lt _ (by omega), zero_smul]

/-- The two reflection operators are mutually inverse. The hypotheses are the divided-power
relations at a vector `x` of weight `n`, killed by `e^(r)` for `r ≥ B`. -/
private theorem reflectionOp_reflectionOp (u : kˣ) (n B : ℕ) (f e : ℕ → V →ₗ[k] V) (x : V)
    (hB : ∀ r, B ≤ r → e r x = 0) (h0 : f 0 (e 0 x) = x)
    (hee : ∀ a b, e a (e b x) = quantumBinomial (u : k) (a + b) a • e (a + b) x)
    (hff : ∀ a b y, f a (f b y) = quantumBinomial (u : k) (a + b) a • f (a + b) y)
    (hef : ∀ c d, e (n + d) (f (n + c + d) (e c x)) = ∑ t ∈ range (n + d + 1),
      quantumBinomial (u : k) (n + c) t • f (n + c + d - t) (e (n + d - t) (e c x))) :
    reflectionOp u⁻¹ n B e f (reflectionOp u n B f e x) = x := by
  have hB0 : B = 0 → x = 0 := fun h => by rw [← h0, hB 0 (by omega), map_zero]
  rcases Nat.eq_zero_or_pos B with hBz | hBpos
  · rw [hB0 hBz, map_zero, map_zero]
  calc reflectionOp u⁻¹ n B e f (reflectionOp u n B f e x)
      = ∑ d ∈ range B, ∑ c ∈ range B, ∑ r ∈ range B, ((-1 : k) ^ c * (u : k) ^ (c : ℤ) *
          ((-1 : k) ^ d * (u : k) ^ (-(d : ℤ)) * quantumBinomial (u : k) (n + c + d) d *
            (if d ≤ r then quantumBinomial (u : k) (n + c) (r - d) else 0)) *
          (if c ≤ r then quantumBinomial (u : k) r c else 0)) • f r (e r x) := by
        rw [reflectionOp_apply, reflectionOp_apply]
        refine sum_congr rfl fun d _ => ?_
        simp only [map_sum, map_smul, smul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [hff, show d + (n + c) = n + c + d by omega, map_smul,
          e_f_e_apply u n B f e x hB hee hef, smul_sum, smul_sum, smul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [smul_smul, smul_smul, smul_smul, Units.val_inv_eq_inv_val, inv_zpow']
        congr 1
        ring
    _ = ∑ r ∈ range B, (if r = 0 then (1 : k) else 0) • f r (e r x) := by
        rw [sum_comm, sum_congr rfl fun c _ => sum_comm, sum_comm]
        refine sum_congr rfl fun r hr => ?_
        simp only [← sum_smul]
        rw [sum_sum_quantumBinomial_mul u n (mem_range.mp hr)]
    _ = x := by simp [ite_smul, hBpos.ne', h0]

private theorem hasFiniteSupport_nilpotentSum (s : k) (n : ℕ) (f : ℕ → V →ₗ[k] V)
    {e : ℕ → V →ₗ[k] V} {x : V} (he : ∃ B, ∀ r, B ≤ r → e r x = 0) :
    (Function.support fun c => s ^ c • f (n + c) (e c x)).Finite := by
  obtain ⟨B, hB⟩ := he
  refine (Set.finite_Iio B).subset fun c hc => ?_
  by_contra hcB
  exact hc (by simp [hB c (not_lt.mp hcB)])

/-- `∑_c s^c f^(n+c) e^(c)`, for a locally nilpotent family `e`. -/
private noncomputable def nilpotentSum (s : k) (n : ℕ) (f e : ℕ → V →ₗ[k] V)
    (he : ∀ x, ∃ B, ∀ r, B ≤ r → e r x = 0) : V →ₗ[k] V where
  toFun x := ∑ᶠ c, s ^ c • f (n + c) (e c x)
  map_add' x y := by
    simp only [map_add, smul_add]
    exact finsum_add_distrib (hasFiniteSupport_nilpotentSum s n f (he x))
      (hasFiniteSupport_nilpotentSum s n f (he y))
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, smul_finsum, smul_comm a]

private theorem nilpotentSum_apply (s : k) (n : ℕ) (f e : ℕ → V →ₗ[k] V)
    (he : ∀ x, ∃ B, ∀ r, B ≤ r → e r x = 0) (x : V) :
    nilpotentSum s n f e he x = ∑ᶠ c, s ^ c • f (n + c) (e c x) := rfl

private theorem nilpotentSum_eq_reflectionOp (u : kˣ) (n : ℕ) (f e : ℕ → V →ₗ[k] V)
    (he : ∀ x, ∃ B, ∀ r, B ≤ r → e r x = 0) {x : V} {B : ℕ} (hB : ∀ r, B ≤ r → e r x = 0) :
    nilpotentSum (-(u : k)) n f e he x = reflectionOp u n B f e x := by
  rw [nilpotentSum_apply, reflectionOp_apply, finsum_eq_sum_of_support_subset (s := range B)]
  · refine sum_congr rfl fun c _ => ?_
    rw [neg_pow, zpow_natCast]
  · intro c hc
    rw [coe_range, Set.mem_Iio]
    by_contra hcB
    exact hc (by simp [hB c (not_lt.mp hcB)])

/-- `reflectionOp_reflectionOp` for the sums without truncation. -/
private theorem nilpotentSum_nilpotentSum (u : kˣ) (n : ℕ) (f e : ℕ → V →ₗ[k] V)
    (he : ∀ x, ∃ B, ∀ r, B ≤ r → e r x = 0) (hf : ∀ x, ∃ B, ∀ r, B ≤ r → f r x = 0) (x : V)
    (h0 : f 0 (e 0 x) = x)
    (hee : ∀ a b, e a (e b x) = quantumBinomial (u : k) (a + b) a • e (a + b) x)
    (hff : ∀ a b y, f a (f b y) = quantumBinomial (u : k) (a + b) a • f (a + b) y)
    (hef : ∀ c d, e (n + d) (f (n + c + d) (e c x)) = ∑ t ∈ range (n + d + 1),
      quantumBinomial (u : k) (n + c) t • f (n + c + d - t) (e (n + d - t) (e c x))) :
    nilpotentSum (-((u⁻¹ : kˣ) : k)) n e f hf (nilpotentSum (-(u : k)) n f e he x) = x := by
  obtain ⟨B₁, hB₁⟩ := he x
  obtain ⟨B₂, hB₂⟩ := hf (nilpotentSum (-(u : k)) n f e he x)
  have hB (r) (hr : max B₁ B₂ ≤ r) : e r x = 0 := hB₁ r (by omega)
  rw [nilpotentSum_eq_reflectionOp u⁻¹ n _ _ hf (B := max B₁ B₂) fun r hr => hB₂ r (by omega),
    nilpotentSum_eq_reflectionOp u n _ _ he hB]
  exact reflectionOp_reflectionOp u n _ f e x hB h0 hee hff hef

end Operators

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M} {i : ι}

variable (D k M i) in
/-- The action of `Eᵢ^(r)`. -/
private noncomputable def actE (r : ℕ) : M →ₗ[k] M :=
  Algebra.lsmul k k M (specializedDividedE D k i r)

variable (D k M i) in
/-- The action of `Fᵢ^(r)`. -/
private noncomputable def actF (r : ℕ) : M →ₗ[k] M :=
  Algebra.lsmul k k M (specializedDividedF D k i r)

private theorem actE_apply (r : ℕ) (x : M) : actE D k M i r x = specializedDividedE D k i r • x :=
  rfl

private theorem actF_apply (r : ℕ) (x : M) : actF D k M i r x = specializedDividedF D k i r • x :=
  rfl

omit [DecidableEq ι] in
private theorem laurentEval_pow_laurentQuantumBinomial (n m : ℕ) :
    laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i) (laurentQuantumBinomial n m) =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m := by
  rw [laurentEval_laurentQuantumBinomial, Units.val_pow_eq_pow_val, val_laurentParameterUnit]

private theorem actE_actE {u : k}
    (hu : ∀ n m, quantumBinomial u n m =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m) (a b : ℕ) (x : M) :
    actE D k M i a (actE D k M i b x) = quantumBinomial u (a + b) a • actE D k M i (a + b) x := by
  rw [actE_apply, actE_apply, actE_apply, ← mul_smul,
    specializedDividedE_mul_eq_quantumBinomial_smul, hu, smul_assoc]

private theorem actF_actF {u : k}
    (hu : ∀ n m, quantumBinomial u n m =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m) (a b : ℕ) (x : M) :
    actF D k M i a (actF D k M i b x) = quantumBinomial u (a + b) a • actF D k M i (a + b) x := by
  rw [actF_apply, actF_apply, actF_apply, ← mul_smul,
    specializedDividedF_mul_eq_quantumBinomial_smul, hu, smul_assoc]

/-- On vectors of weight `μ` with `⟨μ, hᵢ⟩ = n ≥ 0`, the sum with `E` outside inverts the sum with
`F` outside. -/
private theorem SatisfiesWeightLaws.nilpotentSum_E_F (h : SatisfiesWeightLaws D M w) {u : kˣ}
    (hu : ∀ n m, quantumBinomial (u : k) n m =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m)
    (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → actE D k M i r x = 0)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → actF D k M i r x = 0) {μ : X} {n : ℕ}
    (hn : D.pairing μ (D.coroot i) = n) {x : M} (hx : x ∈ w μ) :
    nilpotentSum (-((u⁻¹ : kˣ) : k)) n (actE D k M i) (actF D k M i) hF
      (nilpotentSum (-(u : k)) n (actF D k M i) (actE D k M i) hE x) = x := by
  refine nilpotentSum_nilpotentSum u n _ _ hE hF x (by simp [actE_apply, actF_apply])
    (fun a b => actE_actE hu a b x) (actF_actF hu) fun c d => ?_
  simp only [actE_apply, actF_apply]
  rw [h.dividedE_smul_dividedF_smul (h.dividedE_smul_mem hx i c), min_eq_left (by omega)]
  refine sum_congr rfl fun t _ => ?_
  have hc : D.pairing (μ + c • D.root i) (D.coroot i) + (n + d : ℕ) - (n + c + d : ℕ) =
      ((n + c : ℕ) : ℤ) := by
    rw [D.pairing_add_nsmul_root_coroot_self, hn]
    push_cast
    ring
  rw [hc, signedLaurentQuantumBinomial_natCast, laurentEval_pow_laurentQuantumBinomial, hu]

/-- On vectors of weight `μ` with `⟨μ, hᵢ⟩ = -n ≤ 0`, the sum with `F` outside inverts the sum with
`E` outside. -/
private theorem SatisfiesWeightLaws.nilpotentSum_F_E (h : SatisfiesWeightLaws D M w) {u : kˣ}
    (hu : ∀ n m, quantumBinomial (u : k) n m =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m)
    (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → actE D k M i r x = 0)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → actF D k M i r x = 0) {μ : X} {n : ℕ}
    (hn : D.pairing μ (D.coroot i) = -n) {x : M} (hx : x ∈ w μ) :
    nilpotentSum (-((u⁻¹ : kˣ) : k)) n (actF D k M i) (actE D k M i) hE
      (nilpotentSum (-(u : k)) n (actE D k M i) (actF D k M i) hF x) = x := by
  refine nilpotentSum_nilpotentSum u n _ _ hF hE x (by simp [actE_apply, actF_apply])
    (fun a b => actF_actF hu a b x) (actE_actE hu) fun c d => ?_
  simp only [actE_apply, actF_apply]
  rw [h.dividedF_smul_dividedE_smul (h.dividedF_smul_mem hx i c), min_eq_left (by omega)]
  refine sum_congr rfl fun t _ => ?_
  have hc : -D.pairing (μ - c • D.root i) (D.coroot i) + (n + d : ℕ) - (n + c + d : ℕ) =
      ((n + c : ℕ) : ℤ) := by
    rw [D.pairing_sub_nsmul_root_coroot_self, hn]
    push_cast
    ring
  rw [hc, signedLaurentQuantumBinomial_natCast, laurentEval_pow_laurentQuantumBinomial, hu]

omit [DecidableEq ι] in
private theorem reflection_eq_sub {μ : X} {n : ℕ} (hn : D.pairing μ (D.coroot i) = n) :
    D.reflection i μ = μ - n • D.root i := by
  rw [D.reflection_apply, hn, natCast_zsmul]

omit [DecidableEq ι] in
private theorem reflection_eq_add {μ : X} {n : ℕ} (hn : D.pairing μ (D.coroot i) = -n) :
    D.reflection i μ = μ + n • D.root i := by
  rw [D.reflection_apply, hn, neg_smul, natCast_zsmul, sub_neg_eq_add]

private theorem SatisfiesWeightLaws.nilpotentSum_F_E_mem (h : SatisfiesWeightLaws D M w) (s : k)
    (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → actE D k M i r x = 0) {μ : X} {n : ℕ}
    (hn : D.pairing μ (D.coroot i) = n) {x : M} (hx : x ∈ w μ) :
    nilpotentSum s n (actF D k M i) (actE D k M i) hE x ∈ w (D.reflection i μ) := by
  rw [nilpotentSum_apply, reflection_eq_sub hn]
  refine finsum_induction (· ∈ w (μ - n • D.root i)) (zero_mem _) (fun _ _ => add_mem) fun c =>
    Submodule.smul_mem _ _ ?_
  simp only [actE_apply, actF_apply]
  convert h.dividedF_smul_mem (h.dividedE_smul_mem hx i c) i (n + c) using 2
  rw [add_smul]
  abel

private theorem SatisfiesWeightLaws.nilpotentSum_E_F_mem (h : SatisfiesWeightLaws D M w) (s : k)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → actF D k M i r x = 0) {μ : X} {n : ℕ}
    (hn : D.pairing μ (D.coroot i) = -n) {x : M} (hx : x ∈ w μ) :
    nilpotentSum s n (actE D k M i) (actF D k M i) hF x ∈ w (D.reflection i μ) := by
  rw [nilpotentSum_apply, reflection_eq_add hn]
  refine finsum_induction (· ∈ w (μ + n • D.root i)) (zero_mem _) (fun _ _ => add_mem) fun c =>
    Submodule.smul_mem _ _ ?_
  simp only [actE_apply, actF_apply]
  convert h.dividedE_smul_mem (h.dividedF_smul_mem hx i c) i (n + c) using 2
  rw [add_smul]
  abel

private theorem actE_nilpotent
    (h : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0) (x : M) :
    ∃ B, ∀ r, B ≤ r → actE D k M i r x = 0 := by
  simpa only [actE_apply] using h x

private theorem actF_nilpotent
    (h : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0) (x : M) :
    ∃ B, ∀ r, B ≤ r → actF D k M i r x = 0 := by
  simpa only [actF_apply] using h x

/-- The map `M_μ → M_(sᵢμ)` at the parameter `u`, as an endomorphism of `M`: `u = qᵢ` gives
`reflectionEquiv`. -/
private noncomputable def reflectionFun (u : kˣ)
    (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0) (μ : X) : M →ₗ[k] M :=
  if 0 ≤ D.pairing μ (D.coroot i) then
    (-(u : k)) ^ (D.pairing μ (D.coroot i)).toNat •
      nilpotentSum (-(u : k)) (D.pairing μ (D.coroot i)).toNat
        (actF D k M i) (actE D k M i) (actE_nilpotent hE)
  else nilpotentSum (-(u : k)) (-D.pairing μ (D.coroot i)).toNat
    (actE D k M i) (actF D k M i) (actF_nilpotent hF)

/-- The inverse of `reflectionFun`, as a map from the weight space of `sᵢμ`. -/
private noncomputable def reflectionInv (u : kˣ)
    (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0) (μ : X) : M →ₗ[k] M :=
  if 0 ≤ D.pairing μ (D.coroot i) then
    (-((u⁻¹ : kˣ) : k)) ^ (D.pairing μ (D.coroot i)).toNat •
      nilpotentSum (-((u⁻¹ : kˣ) : k)) (D.pairing μ (D.coroot i)).toNat
        (actE D k M i) (actF D k M i) (actF_nilpotent hF)
  else nilpotentSum (-((u⁻¹ : kˣ) : k)) (-D.pairing μ (D.coroot i)).toNat
    (actF D k M i) (actE D k M i) (actE_nilpotent hE)

section Cases

variable {u : kˣ} {hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0}
  {hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0} {μ : X} {n : ℕ}

private theorem reflectionFun_of_eq_natCast (hn : D.pairing μ (D.coroot i) = n) :
    reflectionFun u hE hF μ =
      (-(u : k)) ^ n •
        nilpotentSum (-(u : k)) n (actF D k M i) (actE D k M i) (actE_nilpotent hE) := by
  rw [reflectionFun, ite_eq_left (by omega)]
  simp only [hn, Int.toNat_natCast]

private theorem reflectionFun_of_eq_neg (h0 : 0 < n) (hn : D.pairing μ (D.coroot i) = -n) :
    reflectionFun u hE hF μ =
      nilpotentSum (-(u : k)) n (actE D k M i) (actF D k M i) (actF_nilpotent hF) := by
  rw [reflectionFun, ite_eq_right (by omega)]
  simp only [hn, neg_neg, Int.toNat_natCast]

private theorem reflectionInv_of_eq_natCast (hn : D.pairing μ (D.coroot i) = n) :
    reflectionInv u hE hF μ = (-((u⁻¹ : kˣ) : k)) ^ n •
      nilpotentSum (-((u⁻¹ : kˣ) : k)) n (actE D k M i) (actF D k M i) (actF_nilpotent hF) := by
  rw [reflectionInv, ite_eq_left (by omega)]
  simp only [hn, Int.toNat_natCast]

private theorem reflectionInv_of_eq_neg (h0 : 0 < n) (hn : D.pairing μ (D.coroot i) = -n) :
    reflectionInv u hE hF μ =
      nilpotentSum (-((u⁻¹ : kˣ) : k)) n (actF D k M i) (actE D k M i) (actE_nilpotent hE) := by
  rw [reflectionInv, ite_eq_right (by omega)]
  simp only [hn, neg_neg, Int.toNat_natCast]

omit [DecidableEq ι] in
private theorem pairing_cases (μ : X) : (∃ n : ℕ, D.pairing μ (D.coroot i) = n) ∨
    ∃ n : ℕ, 0 < n ∧ D.pairing μ (D.coroot i) = -n := by
  rcases le_or_gt 0 (D.pairing μ (D.coroot i)) with h | h
  · exact .inl ⟨_, (Int.toNat_of_nonneg h).symm⟩
  · exact .inr ⟨(-D.pairing μ (D.coroot i)).toNat, by omega, by omega⟩

omit [DecidableEq ι] in
private theorem pairing_reflection_coroot (μ : X) :
    D.pairing (D.reflection i μ) (D.coroot i) = -D.pairing μ (D.coroot i) := by
  rw [D.pairing_reflection, D.coreflection_coroot_self, map_neg]

omit [Algebra ℤ[T;T⁻¹] k] in
private theorem neg_pow_mul_neg_inv_pow (u : kˣ) (n : ℕ) :
    (-(u : k)) ^ n * (-((u⁻¹ : kˣ) : k)) ^ n = 1 := by
  rw [← mul_pow, neg_mul_neg, Units.mul_inv, one_pow]

variable (hu : ∀ n m, quantumBinomial (u : k) n m =
  quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m)
include hu

private theorem SatisfiesWeightLaws.reflectionInv_reflectionFun (h : SatisfiesWeightLaws D M w)
    {x : M} (hx : x ∈ w μ) : reflectionInv u hE hF μ (reflectionFun u hE hF μ x) = x := by
  rcases pairing_cases (D := D) (i := i) μ with ⟨n, hn⟩ | ⟨n, h0, hn⟩
  · rw [reflectionInv_of_eq_natCast hn, reflectionFun_of_eq_natCast hn, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul,
      h.nilpotentSum_E_F hu (actE_nilpotent hE) (actF_nilpotent hF) hn hx, smul_smul, mul_comm,
      neg_pow_mul_neg_inv_pow, one_smul]
  · rw [reflectionInv_of_eq_neg h0 hn, reflectionFun_of_eq_neg h0 hn,
      h.nilpotentSum_F_E hu (actE_nilpotent hE) (actF_nilpotent hF) hn hx]

private theorem SatisfiesWeightLaws.reflectionFun_reflectionInv (h : SatisfiesWeightLaws D M w)
    {x : M} (hx : x ∈ w (D.reflection i μ)) :
    reflectionFun u hE hF μ (reflectionInv u hE hF μ x) = x := by
  have hu' (n m : ℕ) : quantumBinomial ((u⁻¹ : kˣ) : k) n m =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m := by
    rw [Units.val_inv_eq_inv_val, quantumBinomial_inv, hu]
  have hp := pairing_reflection_coroot (D := D) (i := i) μ
  rcases pairing_cases (D := D) (i := i) μ with ⟨n, hn⟩ | ⟨n, h0, hn⟩
  · have := h.nilpotentSum_F_E hu' (actE_nilpotent hE) (actF_nilpotent hF)
      (hp.trans (by rw [hn])) hx
    rw [inv_inv] at this
    rw [reflectionInv_of_eq_natCast hn, reflectionFun_of_eq_natCast hn, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, this, smul_smul, neg_pow_mul_neg_inv_pow, one_smul]
  · have := h.nilpotentSum_E_F hu' (actE_nilpotent hE) (actF_nilpotent hF)
      (hp.trans (by rw [hn, neg_neg])) hx
    rw [inv_inv] at this
    rw [reflectionInv_of_eq_neg h0 hn, reflectionFun_of_eq_neg h0 hn, this]

omit hu

private theorem SatisfiesWeightLaws.reflectionFun_mem (h : SatisfiesWeightLaws D M w)
    {x : M} (hx : x ∈ w μ) : reflectionFun u hE hF μ x ∈ w (D.reflection i μ) := by
  rcases pairing_cases (D := D) (i := i) μ with ⟨n, hn⟩ | ⟨n, h0, hn⟩
  · rw [reflectionFun_of_eq_natCast hn]
    exact Submodule.smul_mem _ _ (h.nilpotentSum_F_E_mem _ (actE_nilpotent hE) hn hx)
  · rw [reflectionFun_of_eq_neg h0 hn]
    exact h.nilpotentSum_E_F_mem _ (actF_nilpotent hF) hn hx

private theorem SatisfiesWeightLaws.reflectionInv_mem (h : SatisfiesWeightLaws D M w)
    {x : M} (hx : x ∈ w (D.reflection i μ)) : reflectionInv u hE hF μ x ∈ w μ := by
  have hp := pairing_reflection_coroot (D := D) (i := i) μ
  rw [← D.reflection_reflection i μ]
  rcases pairing_cases (D := D) (i := i) μ with ⟨n, hn⟩ | ⟨n, h0, hn⟩
  · rw [D.reflection_reflection, reflectionInv_of_eq_natCast hn, ← D.reflection_reflection i μ]
    exact Submodule.smul_mem _ _
      (h.nilpotentSum_E_F_mem _ (actF_nilpotent hF) (hp.trans (by rw [hn])) hx)
  · rw [D.reflection_reflection, reflectionInv_of_eq_neg h0 hn, ← D.reflection_reflection i μ]
    exact h.nilpotentSum_F_E_mem _ (actE_nilpotent hE) (hp.trans (by rw [hn, neg_neg])) hx

end Cases

omit [DecidableEq ι] in
private theorem quantumBinomial_unit_pow (n m : ℕ) :
    quantumBinomial ((laurentParameterUnit k ^ D.symmetrizer i : kˣ) : k) n m =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) n m := by
  rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit]

/-- **The weight spaces `M_μ` and `M_(sᵢμ)` of a type-1 module are isomorphic**, over every field
and at every `q ∈ kˣ`, when the `Eᵢ^(r)` and the `Fᵢ^(r)` act locally nilpotently on `M`. The
`M_μ = w μ` may be any subspaces that satisfy the weight laws. The map is given by
`reflectionEquiv_apply_of_eq_natCast` and `reflectionEquiv_apply_of_eq_neg_natCast`. -/
noncomputable def SatisfiesWeightLaws.reflectionEquiv (h : SatisfiesWeightLaws D M w) (i : ι)
    (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0) (μ : X) :
    w μ ≃ₗ[k] w (D.reflection i μ) :=
  .ofLinearMap
    ((reflectionFun (laurentParameterUnit k ^ D.symmetrizer i) hE hF μ).restrict
      fun _ => h.reflectionFun_mem)
    ((reflectionInv (laurentParameterUnit k ^ D.symmetrizer i) hE hF μ).restrict
      fun _ => h.reflectionInv_mem)
    (LinearMap.ext fun x => Subtype.ext
      (h.reflectionFun_reflectionInv quantumBinomial_unit_pow x.property))
    (LinearMap.ext fun x => Subtype.ext
      (h.reflectionInv_reflectionFun quantumBinomial_unit_pow x.property))

section Apply

variable (h : SatisfiesWeightLaws D M w)
  (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
  (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0) {μ : X} {n : ℕ}

private theorem coe_reflectionEquiv (x : w μ) : (h.reflectionEquiv i hE hF μ x : M) =
    reflectionFun (laurentParameterUnit k ^ D.symmetrizer i) hE hF μ x := rfl

private theorem coe_reflectionEquiv_symm (y : w (D.reflection i μ)) :
    ((h.reflectionEquiv i hE hF μ).symm y : M) =
      reflectionInv (laurentParameterUnit k ^ D.symmetrizer i) hE hF μ y := rfl

/-- For `n = ⟨μ, hᵢ⟩ ≥ 0`, the isomorphism `M_μ ≃ M_(sᵢμ)` is
`x ↦ ∑_c (-qᵢ)^(n+c) Fᵢ^(n+c) Eᵢ^(c) x`. -/
theorem SatisfiesWeightLaws.reflectionEquiv_apply_of_eq_natCast
    (hn : D.pairing μ (D.coroot i) = n) (x : w μ) :
    (h.reflectionEquiv i hE hF μ x : M) =
      ∑ᶠ c : ℕ, (-(laurentParameter k ^ D.symmetrizer i)) ^ (n + c) •
        specializedDividedF D k i (n + c) • specializedDividedE D k i c • (x : M) := by
  rw [coe_reflectionEquiv, reflectionFun_of_eq_natCast hn, LinearMap.smul_apply,
    nilpotentSum_apply, smul_finsum]
  simp only [smul_smul, ← pow_add, actE_apply, actF_apply, Units.val_pow_eq_pow_val,
    val_laurentParameterUnit]

/-- For `⟨μ, hᵢ⟩ = -n ≤ 0`, the isomorphism `M_μ ≃ M_(sᵢμ)` is
`x ↦ ∑_c (-qᵢ)^c Eᵢ^(n+c) Fᵢ^(c) x`. -/
theorem SatisfiesWeightLaws.reflectionEquiv_apply_of_eq_neg_natCast
    (hn : D.pairing μ (D.coroot i) = -n) (x : w μ) :
    (h.reflectionEquiv i hE hF μ x : M) =
      ∑ᶠ c : ℕ, (-(laurentParameter k ^ D.symmetrizer i)) ^ c •
        specializedDividedE D k i (n + c) • specializedDividedF D k i c • (x : M) := by
  rcases n.eq_zero_or_pos with rfl | h0
  · rw [h.reflectionEquiv_apply_of_eq_natCast hE hF (n := 0) (by simpa using hn)]
    refine finsum_congr fun c => ?_
    rw [zero_add, h.dividedE_smul_dividedF_smul_comm x.property (by simp [hn])]
  rw [coe_reflectionEquiv, reflectionFun_of_eq_neg h0 hn, nilpotentSum_apply]
  simp only [actE_apply, actF_apply, Units.val_pow_eq_pow_val, val_laurentParameterUnit]

/-- For `n = ⟨μ, hᵢ⟩ ≥ 0`, the inverse `M_(sᵢμ) ≃ M_μ` is
`y ↦ ∑_c (-qᵢ⁻¹)^(n+c) Eᵢ^(n+c) Fᵢ^(c) y`. -/
theorem SatisfiesWeightLaws.reflectionEquiv_symm_apply_of_eq_natCast
    (hn : D.pairing μ (D.coroot i) = n) (y : w (D.reflection i μ)) :
    ((h.reflectionEquiv i hE hF μ).symm y : M) =
      ∑ᶠ c : ℕ, (-(laurentParameter k ^ D.symmetrizer i)⁻¹) ^ (n + c) •
        specializedDividedE D k i (n + c) • specializedDividedF D k i c • (y : M) := by
  rw [coe_reflectionEquiv_symm, reflectionInv_of_eq_natCast hn, LinearMap.smul_apply,
    nilpotentSum_apply, smul_finsum]
  simp only [smul_smul, ← pow_add, actE_apply, actF_apply, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, val_laurentParameterUnit]

/-- For `⟨μ, hᵢ⟩ = -n ≤ 0`, the inverse `M_(sᵢμ) ≃ M_μ` is
`y ↦ ∑_c (-qᵢ⁻¹)^c Fᵢ^(n+c) Eᵢ^(c) y`. -/
theorem SatisfiesWeightLaws.reflectionEquiv_symm_apply_of_eq_neg_natCast
    (hn : D.pairing μ (D.coroot i) = -n) (y : w (D.reflection i μ)) :
    ((h.reflectionEquiv i hE hF μ).symm y : M) =
      ∑ᶠ c : ℕ, (-(laurentParameter k ^ D.symmetrizer i)⁻¹) ^ c •
        specializedDividedF D k i (n + c) • specializedDividedE D k i c • (y : M) := by
  rcases n.eq_zero_or_pos with rfl | h0
  · rw [h.reflectionEquiv_symm_apply_of_eq_natCast hE hF (n := 0) (by simpa using hn)]
    refine finsum_congr fun c => ?_
    rw [zero_add, h.dividedE_smul_dividedF_smul_comm y.property
      (by rw [pairing_reflection_coroot, hn]; simp)]
  rw [coe_reflectionEquiv_symm, reflectionInv_of_eq_neg h0 hn, nilpotentSum_apply]
  simp only [actE_apply, actF_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    val_laurentParameterUnit]

/-- **Naturality**: the isomorphisms `M_μ ≃ M_(sᵢμ)` commute with `U_k`-linear maps. -/
theorem SatisfiesWeightLaws.map_reflectionEquiv {M' : Type*} [AddCommGroup M'] [Module k M']
    [Module (IntegralFormBaseChange D k) M'] [IsScalarTower k (IntegralFormBaseChange D k) M']
    {w' : X → Submodule k M'} (h' : SatisfiesWeightLaws D M' w')
    (hE' : ∀ x : M', ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF' : ∀ x : M', ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0)
    (g : M →ₗ[IntegralFormBaseChange D k] M') (x : w μ) (hx : g x ∈ w' μ) :
    g (h.reflectionEquiv i hE hF μ x) = h'.reflectionEquiv i hE' hF' μ ⟨g x, hx⟩ := by
  have key (a : ℕ → k) (u v : ℕ → IntegralFormBaseChange D k)
      (hv : ∃ B, ∀ r, B ≤ r → v r • (x : M) = 0) :
      g (∑ᶠ c, a c • u c • v c • (x : M)) = ∑ᶠ c, a c • u c • v c • g x := by
    obtain ⟨B, hB⟩ := hv
    refine (g.toAddMonoidHom.map_finsum ((Set.finite_Iio B).subset fun c hc => ?_)).trans
      (finsum_congr fun c => ?_)
    · by_contra hcB
      exact hc (by simp [hB c (not_lt.mp hcB)])
    · simp [LinearMap.map_smul_of_tower]
  rcases pairing_cases (D := D) (i := i) μ with ⟨n, hn⟩ | ⟨n, -, hn⟩
  · rw [h.reflectionEquiv_apply_of_eq_natCast hE hF hn,
      h'.reflectionEquiv_apply_of_eq_natCast hE' hF' hn, key _ _ _ (hE x)]
  · rw [h.reflectionEquiv_apply_of_eq_neg_natCast hE hF hn,
      h'.reflectionEquiv_apply_of_eq_neg_natCast hE' hF' hn, key _ _ _ (hF x)]

end Apply

end QuantizedEnvelopingAlgebra

end TauCeti
