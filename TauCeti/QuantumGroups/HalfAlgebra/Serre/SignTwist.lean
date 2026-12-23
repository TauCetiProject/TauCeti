/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

/-!
# The Serre relations at signs

Let `D` be a Cartan datum and `uᵢ` signs with `uᵢ^(-aᵢⱼ) = uⱼ^(-aⱼᵢ)` for `i ≠ j`. The quantum Serre
relations at the parameters `uᵢ`, over a field of characteristic zero, have the coefficients
`uᵢ^(r(r - 1)/2) / r!`. They say that the iterated braided commutators `(ad xᵢ)^(1 - aᵢⱼ) xⱼ` are
zero, where `ad xᵢ` is `y ↦ xᵢ y - uᵢ^(-aᵢⱼ) y xᵢ`.

The Serre algebra with coefficients `uᵢ^(r(r - 1)/2) cᵢ(r)` is a twist of the one with coefficients
`cᵢ(r)`, for any `cᵢ(r)` in any field: there are signs `σᵢⱼ` with `σᵢᵢ = 1` and
`σᵢⱼ σⱼᵢ = uᵢ^(-aᵢⱼ)` for `i ≠ j`, and the operators `x ↦ θᵢ Pᵢ x`, where `Pᵢ` is the automorphism
`θⱼ ↦ σᵢⱼ θⱼ`, satisfy the relations with coefficients `cᵢ(r)`. Applied to `1` they give a linear
map that sends words to nonzero multiples of words. So the graded pieces of the twisted algebra are
not larger.

## Main results

* `TauCeti.SerrePresentation.serreSumWithCoefficients_eq_smul_braidedCommutator`: the relations as
  braided commutators.
* `TauCeti.SerrePresentation.exists_linearMap_twist`: the linear map.
* `TauCeti.SerrePresentation.finrank_gradedPiece_le_of_twist`: the comparison of dimensions.
-/

public section

open TauCeti.QuantizedEnvelopingAlgebra

namespace TauCeti.SerrePresentation

variable {ι X Y k : Type*} [AddCommGroup X] [AddCommGroup Y] [Field k] {D : CartanDatum ι X Y}

/-- There are signs `σᵢⱼ` with `σᵢᵢ = 1` and prescribed symmetric products `σᵢⱼ σⱼᵢ = sᵢⱼ`. -/
private theorem exists_signs {s : ι → ι → k} (hs : ∀ i j, s i j ^ 2 = 1)
    (hsym : ∀ i j, i ≠ j → s i j = s j i) : ∃ σ : ι → ι → k, (∀ i, σ i i = 1) ∧
      (∀ i j, σ i j ^ 2 = 1) ∧ ∀ i j, i ≠ j → σ i j * σ j i = s i j := by
  classical
  let r : ι → ι → Prop := WellOrderingRel
  refine ⟨fun i j => if r i j then s i j else 1, fun i => ite_eq_right (irrefl i), fun i j => ?_,
    fun i j hij => ?_⟩
  · beta_reduce
    split_ifs
    · exact hs i j
    · exact one_pow 2
  · beta_reduce
    rcases trichotomous_of r i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (asymm h), mul_one]
    · exact absurd h hij
    · rw [ite_eq_right (asymm h), ite_eq_left h, one_mul, hsym i j hij]

private theorem sign_identity {u a b : k} {n r : ℕ} (hr : r ≤ n) (hu : u ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : a * b = u ^ (n - 1)) :
    a ^ r * b ^ (n - r) = b ^ n * u ^ n.choose 2 * (u ^ r.choose 2 * u ^ (n - r).choose 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left]
  have h1 : a ^ r * b ^ m = b ^ (r + m) * u ^ ((r + m - 1) * r) := by
    have hb' : (b ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hb, one_pow]
    calc a ^ r * b ^ m = (a * b) ^ r * b ^ m * b ^ r := by
          rw [mul_pow]; linear_combination -(a ^ r * b ^ m) * hb'
      _ = _ := by rw [hab, ← pow_mul, pow_add]; ring
  have h2 : (r + m).choose 2 + (r.choose 2 + m.choose 2) =
      2 * (r.choose 2 + m.choose 2) + r * m := by
    have : (r + m).choose 2 = r.choose 2 + r * m + m.choose 2 := by
      clear hr hab h1
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' m 1, ih,
          Nat.choose_one_right, Nat.choose_one_right]
        ring
    omega
  have h3 : (r + m - 1) * r = 2 * r.choose 2 + r * m := by
    rcases r with _ | r
    · simp
    · have := Nat.triangle_succ r
      have h4 : (r + 1).choose 2 * 2 = (r + 1) * r := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (r + 1)).two_dvd
      rw [mul_comm 2, h4, Nat.add_right_comm, Nat.add_sub_cancel]
      ring
  rw [h1, mul_assoc, ← pow_add, ← pow_add, h2, h3, pow_add u, pow_mul, hu, one_pow, pow_add u,
    pow_mul u 2, hu, one_pow]

variable {c c₁ : ι → ℕ → k} {u : ι → k}

private theorem sign_identity_commutator {u : k} {n r : ℕ} (hr : r ≤ n) (hu : u ^ 2 = 1) :
    (-u ^ (n - 1)) ^ (n - r) =
      (-1) ^ n * u ^ n.choose 2 * ((-1) ^ r * (u ^ r.choose 2 * u ^ (n - r).choose 2)) := by
  have h1 := sign_identity (a := u ^ (n - 1)) (b := 1) hr hu (one_pow 2) (mul_one _)
  rw [one_pow, one_pow, mul_one, one_mul] at h1
  have h4 : (u ^ (n - 1)) ^ (n - r) = (u ^ (n - 1)) ^ r := by
    have h5 : (u ^ (n - 1)) ^ n = 1 := by
      rw [← pow_mul, mul_comm, ← Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd,
        mul_comm _ 2, pow_mul, hu, one_pow]
    have h6 : ((u ^ (n - 1)) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ 2, pow_mul, hu, one_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_sub_cancel_left]
    rw [pow_add] at h5
    linear_combination (u ^ (r + m - 1)) ^ r * h5 - (u ^ (r + m - 1)) ^ m * h6
  have h7 : (-1 : k) ^ (n - r) = (-1) ^ n * (-1) ^ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  rw [neg_pow (u ^ (n - 1)), h4, h1, h7]
  ring

/-- **The iterated braided commutator.** If `u² = 1`, the value at `z` of the `n`-th power of the
braided commutator `y ↦ x y - u^(n - 1) y x` is, up to the sign `(-1)^n u^(n(n - 1)/2)`, the sum of
`(-1)^r u^(r(r - 1)/2 + s(s - 1)/2) (n.choose r) x^r z x^s` over `r + s = n`. -/
theorem braidedCommutator_pow_apply {A : Type*} [Ring A] [Algebra k A] {u : k} (hu : u ^ 2 = 1)
    (x z : A) (n : ℕ) :
    ((LinearMap.mulLeft k x - u ^ (n - 1) • LinearMap.mulRight k x) ^ n) z =
      ((-1) ^ n * u ^ n.choose 2) • ∑ r ∈ Finset.range (n + 1),
        ((-1) ^ r * (u ^ r.choose 2 * u ^ (n - r).choose 2) * n.choose r) •
          (x ^ r * z * x ^ (n - r)) := by
  have hcomm : Commute (LinearMap.mulLeft k x) ((-u ^ (n - 1)) • LinearMap.mulRight k x) :=
    (LinearMap.commute_mulLeft_right x x).smul_right _
  have hsub : LinearMap.mulLeft k x - u ^ (n - 1) • LinearMap.mulRight k x =
      LinearMap.mulLeft k x + (-u ^ (n - 1)) • LinearMap.mulRight k x := by
    ext y
    simp [sub_eq_add_neg]
  rw [hsub, hcomm.add_pow, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  rw [smul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, ← Nat.cast_comm, ← nsmul_eq_mul,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, ← Nat.cast_smul_eq_nsmul k, sign_identity_commutator hr hu]
  simp only [mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  ring

/-- **The Serre polynomial at a sign as a braided commutator.** If `u² = 1` and `n = 1 - aᵢⱼ`, the
Serre polynomial with the coefficients `u^(r(r - 1)/2) / r!` is a nonzero multiple of the value at
`xⱼ` of the `n`-th power of the braided commutator `y ↦ xᵢ y - u^(n - 1) y xᵢ`. -/
theorem serreSumWithCoefficients_eq_smul_braidedCommutator [CharZero k] {A : Type*} [Ring A]
    [Algebra k A] {u : k} (hu : u ^ 2 = 1) (x : ι → A) (i j : ι) :
    serreSumWithCoefficients D (fun n => u ^ n.choose 2 * (n.factorial : k)⁻¹) x i j =
      ((-1) ^ D.serreLength i j * u ^ (D.serreLength i j).choose 2 *
          ((D.serreLength i j).factorial : k)⁻¹) •
        ((LinearMap.mulLeft k (x i) - u ^ (D.serreLength i j - 1) • LinearMap.mulRight k (x i)) ^
          D.serreLength i j) (x j) := by
  rw [serreSumWithCoefficients_def, braidedCommutator_pow_apply hu, smul_smul, Finset.smul_sum]
  generalize D.serreLength i j = n
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have h2 : (n.choose r : k) * (r.factorial * (n - r).factorial) = n.factorial := by
    exact_mod_cast (mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial hr)
  have hf (m : ℕ) : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have h9 : (n.factorial : k)⁻¹ * n.choose r =
      (r.factorial : k)⁻¹ * ((n - r).factorial : k)⁻¹ := by
    rw [← h2]
    have : (n.choose r : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    have := hf r
    have := hf (n - r)
    field_simp
  have h8 : u ^ n.choose 2 * u ^ n.choose 2 = 1 := by rw [← mul_pow, ← pow_two, hu, one_pow]
  have h7 : (-1 : k) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  linear_combination
    (-1) ^ r * u ^ r.choose 2 * u ^ (n - r).choose 2 * (-h9 -
      (n.factorial : k)⁻¹ * n.choose r * ((-1) ^ n * (-1) ^ n * h8 + h7))

/-- If `Pᵢ` is the automorphism `θⱼ ↦ σᵢⱼ θⱼ`, then the operators `x ↦ θᵢ Pᵢ x` satisfy the
relations with the coefficients `c₁`. -/
private theorem serreSumWithCoefficients_twist (hu : ∀ i, u i ^ 2 = 1)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) {σ : ι → ι → k} (hσ1 : ∀ i, σ i i = 1)
    (hσ2 : ∀ i j, σ i j ^ 2 = 1)
    (hσ : ∀ i j, i ≠ j → σ i j * σ j i = u i ^ (-D.cartan i j).toNat)
    {P : ι → HalfSerre D c →ₐ[k] HalfSerre D c}
    (hP : ∀ i j, P i (generator D c j) = σ i j • generator D c j) :
    ∀ i j, i ≠ j → serreSumWithCoefficients D (c₁ i)
      (fun i ↦ LinearMap.mulLeft k (generator D c i) ∘ₗ (P i).toLinearMap) i j = 0 := by
  let Q (i : ι) : Module.End k (HalfSerre D c) :=
    LinearMap.mulLeft k (generator D c i) ∘ₗ (P i).toLinearMap
  have hQ (i : ι) (x) : Q i x = generator D c i * P i x := rfl
  have hPP (i j : ι) (x) : P i (P j x) = P j (P i x) := by
    have : (P i).comp (P j) = (P j).comp (P i) := algHom_ext D c fun a => by
      simp only [AlgHom.comp_apply, hP, map_smul]
      exact smul_comm _ _ _
    exact congr($this x)
  have hPn (i j : ι) (n : ℕ) (x) : P i ((P j ^ n) x) = (P j ^ n) (P i x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, AlgHom.mul_apply, AlgHom.mul_apply, ih, hPP]
  have hQn (i : ι) (n : ℕ) (x) : (Q i ^ n) x = generator D c i ^ n * (P i ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hQ, map_mul, map_pow, hP, hσ1, one_smul, ← mul_assoc,
        ← pow_succ', pow_succ' (P i), AlgHom.mul_apply]
  have hPg (i j : ι) (n : ℕ) : (P i ^ n) (generator D c j) = σ i j ^ n • generator D c j := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, map_smul, hP, smul_smul, ← pow_succ]
  intro i j hij
  refine LinearMap.ext fun x => ?_
  have h := serreSumWithCoefficients_generator D c hij
  have key : serreSumWithCoefficients D (c₁ i) Q i j x =
      (σ j i ^ D.serreLength i j * u i ^ (D.serreLength i j).choose 2) •
        (serreSumWithCoefficients D (c i) (generator D c) i j *
          P j ((P i ^ D.serreLength i j) x)) := by
    rw [serreSumWithCoefficients_def, serreSumWithCoefficients_def, LinearMap.sum_apply,
      Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr : r ≤ D.serreLength i j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have h1 := sign_identity (a := σ i j) hr (hu i) (hσ2 j i) (by
      rw [hσ i j hij, D.serreLength_eq_toNat_add_one hij, Nat.add_sub_cancel])
    generalize D.serreLength i j = n at hr h1 ⊢
    have h0 : (P i ^ r) ((P i ^ (n - r)) x) = (P i ^ n) x := by
      rw [← AlgHom.mul_apply, ← pow_add, Nat.add_sub_cancel' hr]
    have h2 : (Q i ^ r) (Q j ((Q i ^ (n - r)) x)) = (σ i j ^ r * σ j i ^ (n - r)) •
        (generator D c i ^ r * generator D c j * generator D c i ^ (n - r) *
          P j ((P i ^ n) x)) := by
      rw [hQn, hQ, hQn, map_mul (P j), map_pow (P j), hP, map_mul, map_mul, hPg, map_pow,
        map_smul, hPg, hσ1, one_pow, one_smul, ← hPn, h0]
      simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [mul_comm (σ i j ^ r)]
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, h2, h1, hc, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    congr 1
    ring
  rw [key, h, zero_mul, smul_zero, LinearMap.zero_apply]

/-- **Twisting the Serre relations by signs.** Let `uᵢ² = 1` and `uᵢ^(-aᵢⱼ) = uⱼ^(-aⱼᵢ)` for
`i ≠ j`. The Serre algebra with coefficients `uᵢ^(n(n - 1)/2) c₁ᵢ(n)` is, as a graded space, a
quotient of the one with coefficients `c₁ᵢ(n)`: there is a linear map that sends every word in the
generators to a nonzero multiple of the same word. -/
theorem exists_linearMap_twist (hu : ∀ i, u i ^ 2 = 1)
    (hsym : ∀ i j, i ≠ j → u i ^ (-D.cartan i j).toNat = u j ^ (-D.cartan j i).toNat)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) :
    ∃ E : HalfSerre D c₁ →ₗ[k] HalfSerre D c, ∀ l : List ι, ∃ t : k, t ≠ 0 ∧
      E (l.map (generator D c₁)).prod = t • (l.map (generator D c)).prod := by
  obtain ⟨σ, hσ1, hσ2, hσ⟩ := exists_signs (s := fun i j => u i ^ (-D.cartan i j).toNat)
    (fun i j => by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]) hsym
  let P (i : ι) : HalfSerre D c →ₐ[k] HalfSerre D c :=
    lift D c (fun j => σ i j • generator D c j) fun a b hab => by
      rw [serreSumWithCoefficients_smul, serreSumWithCoefficients_generator D c hab, smul_zero]
  have hP (i j : ι) : P i (generator D c j) = σ i j • generator D c j := lift_generator _ _ _ _ j
  let Q (i : ι) : Module.End k (HalfSerre D c) :=
    LinearMap.mulLeft k (generator D c i) ∘ₗ (P i).toLinearMap
  have hQ (i : ι) (x) : Q i x = generator D c i * P i x := rfl
  have hserre := serreSumWithCoefficients_twist hu hc hσ1 hσ2 hσ hP
  let Ψ : HalfSerre D c₁ →ₐ[k] Module.End k (HalfSerre D c) := lift D c₁ Q hserre
  refine ⟨LinearMap.applyₗ (1 : HalfSerre D c) ∘ₗ Ψ.toLinearMap, fun l => ?_⟩
  have hPl (i : ι) (l : List ι) : ∃ t : k, t ≠ 0 ∧
      P i (l.map (generator D c)).prod = t • (l.map (generator D c)).prod := by
    induction l with
    | nil => exact ⟨1, one_ne_zero, by simp⟩
    | cons j l ih =>
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨σ i j * t, mul_ne_zero (fun h0 => ?_) ht, ?_⟩
      · simpa [h0] using hσ2 i j
      · rw [List.map_cons, List.prod_cons, map_mul, hP, h, smul_mul_smul_comm]
  change ∃ t : k, t ≠ 0 ∧ Ψ (l.map (generator D c₁)).prod 1 = _
  induction l with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons i l ih =>
    obtain ⟨t, ht, h⟩ := ih
    obtain ⟨t', ht', h'⟩ := hPl i l
    refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
    have hi : Ψ (generator D c₁ i) = Q i := lift_generator _ _ _ _ i
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, h, map_smul, hi, hQ, h',
      mul_smul_comm, smul_smul, List.map_cons, List.prod_cons]

/-- Let `uᵢ² = 1` and `uᵢ^(-aᵢⱼ) = uⱼ^(-aⱼᵢ)` for `i ≠ j`. The graded pieces of the Serre algebra
with coefficients `uᵢ^(n(n - 1)/2) c₁ᵢ(n)` have at most the dimension of those of the Serre algebra
with coefficients `c₁ᵢ(n)`. -/
theorem finrank_gradedPiece_le_of_twist (hu : ∀ i, u i ^ 2 = 1)
    (hsym : ∀ i j, i ≠ j → u i ^ (-D.cartan i j).toNat = u j ^ (-D.cartan j i).toNat)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) (ν : ι →₀ ℕ) :
    Module.finrank k (gradedPiece D c ν) ≤ Module.finrank k (gradedPiece D c₁ ν) := by
  obtain ⟨E, hE⟩ := exists_linearMap_twist hu hsym hc
  have hle : gradedPiece D c ν ≤ (gradedPiece D c₁ ν).map E := by
    refine (GradedAlgebra.wordSpan_le_iff ν _).2 fun l hl => ?_
    obtain ⟨t, ht, h⟩ := hE l
    exact ⟨t⁻¹ • (l.map (generator D c₁)).prod,
      Submodule.smul_mem _ _ (GradedAlgebra.prod_mem_wordSpan_of_eq hl),
      by rw [map_smul, h, inv_smul_smul₀ ht]⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le E _)

end TauCeti.SerrePresentation
