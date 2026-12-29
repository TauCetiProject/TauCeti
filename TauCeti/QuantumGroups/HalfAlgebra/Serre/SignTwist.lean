/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

import TauCeti.Algebra.Group.OffDiagonal

/-!
# The Serre relations at signs

Let `D` be a Cartan datum and `uᵢ` signs with `uᵢ^(-aᵢⱼ) = uⱼ^(-aⱼᵢ)` for `i ≠ j`. The Serre algebra
with coefficients `uᵢ^(r(r - 1)/2) cᵢ(r)` is a twist of the one with coefficients `cᵢ(r)`, for any
`cᵢ(r)` in any commutative ring: there are signs `σᵢⱼ` with `σᵢᵢ = 1` and `σᵢⱼ σⱼᵢ = uᵢ^(-aᵢⱼ)` for
`i ≠ j`, and the operators `x ↦ θᵢ Pᵢ x`, where `Pᵢ` is the automorphism `θⱼ ↦ σᵢⱼ θⱼ`, satisfy the
relations with coefficients `cᵢ(r)`. Applied to `1` they give a linear map that sends the word
`θ_(i₁) ⋯ θ_(iₙ)` to its multiple by the product of the `σ_(iₚ iₛ)` with `p < s`, a scalar whose
square is `1`. The assumptions are symmetric in the two families of coefficients, and the same signs
`σᵢⱼ` give the inverse map. So the two algebras are isomorphic as graded modules, and their graded
pieces have the same rank.

For `cᵢ(r) = 1 / r!` in characteristic zero, the coefficients `uᵢ^(r(r - 1)/2) / r!` are the values
at `v = uᵢ` of `1 / [r]!`, where `[r]!` is the quantum factorial as a Laurent polynomial in `v`. The
relations then say that iterated braided commutators vanish, see
`TauCeti.QuantizedEnvelopingAlgebra.serreSumWithCoefficients_eq_smul_mulLeft_sub_smul_pow_apply`.
Relations of this kind define the target of the quantum Frobenius map on positive halves.

## Main results

* `TauCeti.SerrePresentation.exists_linearEquiv_twist`: the linear equivalence. It maps each graded
  piece onto the piece of the same degree.
* `TauCeti.SerrePresentation.finrank_gradedPiece_eq_of_twist`: the equality of ranks.

## References

* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Theorem 6.1, for the target of the
  quantum Frobenius map.
-/

public section

open TauCeti.QuantizedEnvelopingAlgebra

namespace TauCeti.SerrePresentation

variable {ι X Y k : Type*} [AddCommGroup X] [AddCommGroup Y] [CommRing k] {D : CartanDatum ι X Y}

variable {c c₁ : ι → ℕ → k} {u : ι → k}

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
  have hQ (i : ι) (x) : Q i x = generator D c i * P i x := by
    simp only [Q, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  have hPP (i j : ι) : Commute (P i) (P j) := algHom_ext D c fun a => by
    simp only [AlgHom.mul_apply, hP, map_smul, smul_comm (σ i a)]
  have hPn (i j : ι) (n : ℕ) (x) : P i ((P j ^ n) x) = (P j ^ n) (P i x) := by
    simpa only [AlgHom.mul_apply] using congr($(((hPP i j).pow_right n).eq) x)
  have hQn (i : ι) (n : ℕ) (x) : (Q i ^ n) x = generator D c i ^ n * (P i ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hQ]
      simp only [map_mul, map_pow, hP, hσ1, one_smul, pow_succ', AlgHom.mul_apply, mul_assoc]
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
    have h1 := pow_mul_pow_sub_eq_of_mul_eq_pow (a := σ i j) hr (hu i) (hσ2 j i) (by
      rw [hσ i j hij, D.serreLength_eq_toNat_add_one hij, Nat.add_sub_cancel])
    generalize D.serreLength i j = n at hr h1 ⊢
    have h0 : (P i ^ r) ((P i ^ (n - r)) x) = (P i ^ n) x := by
      rw [← AlgHom.mul_apply, pow_mul_pow_sub _ hr]
    have h2 : (Q i ^ r) (Q j ((Q i ^ (n - r)) x)) = (σ i j ^ r * σ j i ^ (n - r)) •
        (generator D c i ^ r * generator D c j * generator D c i ^ (n - r) *
          P j ((P i ^ n) x)) := by
      rw [hQn, hQ, hQn]
      simp only [map_mul, map_pow, map_smul, hP, hPg, hσ1, one_pow, one_smul, ← hPn, h0, smul_pow,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm (σ i j ^ r)]
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, h2, h1, hc, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    congr 1
    ring
  rw [key, h, zero_mul, smul_zero, LinearMap.zero_apply]

/-- The product of the `σ iₚ iₛ` with `p < s`, for the word `i₁, …, iₙ`. -/
private def wordSign (σ : ι → ι → k) : List ι → k
  | [] => 1
  | i :: l => wordSign σ l * (l.map (σ i)).prod

private theorem wordSign_sq {σ : ι → ι → k} (hσ2 : ∀ i j, σ i j ^ 2 = 1) (l : List ι) :
    wordSign σ l ^ 2 = 1 := by
  have h (i : ι) (l : List ι) : (l.map (σ i)).prod ^ 2 = 1 := by
    induction l with
    | nil => simp
    | cons j l ih => rw [List.map_cons, List.prod_cons, mul_pow, hσ2, ih, one_mul]
  induction l with
  | nil => simp [wordSign]
  | cons i l ih => rw [wordSign, mul_pow, ih, h, one_mul]

/-- One direction of the equivalence, for given signs `σ`: if `uᵢ² = σᵢⱼ² = σᵢᵢ = 1` and
`σᵢⱼ σⱼᵢ = uᵢ^(-aᵢⱼ)` for `i ≠ j`, there is a linear map from the Serre algebra with coefficients
`c₁ᵢ(n)` to the one with coefficients `uᵢ^(n(n - 1)/2) c₁ᵢ(n)` that multiplies each word by
`wordSign σ`. -/
private theorem exists_linearMap_wordSign (hu : ∀ i, u i ^ 2 = 1)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) {σ : ι → ι → k} (hσ1 : ∀ i, σ i i = 1)
    (hσ2 : ∀ i j, σ i j ^ 2 = 1)
    (hσ : ∀ i j, i ≠ j → σ i j * σ j i = u i ^ (-D.cartan i j).toNat) :
    ∃ E : HalfSerre D c₁ →ₗ[k] HalfSerre D c, ∀ l : List ι,
      E (l.map (generator D c₁)).prod = wordSign σ l • (l.map (generator D c)).prod := by
  let P (i : ι) : HalfSerre D c →ₐ[k] HalfSerre D c :=
    lift D c (fun j => σ i j • generator D c j) fun a b hab => by
      rw [serreSumWithCoefficients_smul, serreSumWithCoefficients_generator D c hab, smul_zero]
  have hP (i j : ι) : P i (generator D c j) = σ i j • generator D c j := lift_generator _ _ _ _ j
  let Ψ : HalfSerre D c₁ →ₐ[k] Module.End k (HalfSerre D c) :=
    lift D c₁ _ (serreSumWithCoefficients_twist hu hc hσ1 hσ2 hσ hP)
  have hΨ (i : ι) (x) : Ψ (generator D c₁ i) x = generator D c i * P i x := by
    rw [lift_generator, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  have hPl (i : ι) (l : List ι) : P i (l.map (generator D c)).prod =
      (l.map (σ i)).prod • (l.map (generator D c)).prod := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons, List.prod_cons, map_mul, hP, ih, smul_mul_smul_comm]
  refine ⟨LinearMap.applyₗ (1 : HalfSerre D c) ∘ₗ Ψ.toLinearMap, fun l => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply]
  induction l with
  | nil => simp [wordSign]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, map_smul, hΨ, hPl,
      mul_smul_comm, smul_smul, wordSign]

/-- **Twisting the Serre relations by signs.** Let `uᵢ² = 1` and `uᵢ^(-aᵢⱼ) = uⱼ^(-aⱼᵢ)` for
`i ≠ j`. Over any commutative ring there is a linear equivalence from the Serre algebra with
coefficients `c₁ᵢ(n)` to the one with coefficients `uᵢ^(n(n - 1)/2) c₁ᵢ(n)` that sends every word in
the generators to a multiple `t` of the same word with `t² = 1`. It maps the graded piece of each
degree onto the graded piece of the same degree. -/
theorem exists_linearEquiv_twist (hu : ∀ i, u i ^ 2 = 1)
    (hsym : ∀ i j, i ≠ j → u i ^ (-D.cartan i j).toNat = u j ^ (-D.cartan j i).toNat)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) :
    ∃ E : HalfSerre D c₁ ≃ₗ[k] HalfSerre D c,
      (∀ l : List ι, ∃ t : k, t ^ 2 = 1 ∧
        E (l.map (generator D c₁)).prod = t • (l.map (generator D c)).prod) ∧
      ∀ ν, (gradedPiece D c₁ ν).map (E : HalfSerre D c₁ →ₗ[k] HalfSerre D c) =
        gradedPiece D c ν := by
  obtain ⟨σ, hσ1, hσs, hσ⟩ := exists_diag_eq_one_mul_swap_eq_of_symm
    (fun i j => u i ^ (-D.cartan i j).toNat) hsym
  have hσ2 (i j : ι) : σ i j ^ 2 = 1 := by
    rcases hσs i j with h | h
    · rw [h, one_pow]
    · rw [h, ← pow_mul, mul_comm, pow_mul, hu, one_pow]
  have hc' (i : ι) (n : ℕ) : c₁ i n = u i ^ n.choose 2 * c i n := by
    rw [hc, ← mul_assoc, ← mul_pow, ← pow_two, hu, one_pow, one_mul]
  have ht (l : List ι) : wordSign σ l * wordSign σ l = 1 := by rw [← pow_two, wordSign_sq hσ2]
  -- The same signs `σ` work in both directions, and the scalars of a word multiply to `1`.
  obtain ⟨E, hE⟩ := exists_linearMap_wordSign hu hc hσ1 hσ2 hσ
  obtain ⟨F, hF⟩ := exists_linearMap_wordSign hu hc' hσ1 hσ2 hσ
  have hid {c : ι → ℕ → k} (f : Module.End k (HalfSerre D c))
      (hf : ∀ l : List ι, f (l.map (generator D c)).prod = (l.map (generator D c)).prod) :
      f = LinearMap.id := by
    refine LinearMap.eqLocus_eq_top.1 (top_le_iff.1 ?_)
    rw [← iSup_gradedPiece D c]
    exact iSup_le fun ν => (GradedAlgebra.wordSpan_le_iff ν _).2 fun l _ => hf l
  refine ⟨.ofLinearMap E F (hid _ fun l => ?_) (hid _ fun l => ?_),
    fun l => ⟨wordSign σ l, wordSign_sq hσ2 l, hE l⟩, fun ν => le_antisymm ?_ ?_⟩
  · rw [LinearMap.comp_apply, hF, map_smul, hE, smul_smul, ht, one_smul]
  · rw [LinearMap.comp_apply, hE, map_smul, hF, smul_smul, ht, one_smul]
  · refine Submodule.map_le_iff_le_comap.2 ((GradedAlgebra.wordSpan_le_iff ν _).2 fun l hl => ?_)
    have h := Submodule.smul_mem _ (wordSign σ l)
      (GradedAlgebra.prod_mem_wordSpan_of_eq (R := k) (e := generator D c) hl)
    rwa [← hE] at h
  · refine (GradedAlgebra.wordSpan_le_iff ν _).2 fun l hl =>
      ⟨_, Submodule.smul_mem _ (wordSign σ l) (GradedAlgebra.prod_mem_wordSpan_of_eq hl), ?_⟩
    exact (map_smul E _ _).trans (by rw [hE, smul_smul, ht, one_smul])

/-- **The ranks at signs.** Let `uᵢ² = 1` and `uᵢ^(-aᵢⱼ) = uⱼ^(-aⱼᵢ)` for `i ≠ j`. Over any
commutative ring, the graded pieces of the Serre algebra with coefficients `uᵢ^(n(n - 1)/2) c₁ᵢ(n)`
have the same `finrank` as those of the Serre algebra with coefficients `c₁ᵢ(n)`. -/
theorem finrank_gradedPiece_eq_of_twist (hu : ∀ i, u i ^ 2 = 1)
    (hsym : ∀ i j, i ≠ j → u i ^ (-D.cartan i j).toNat = u j ^ (-D.cartan j i).toNat)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) (ν : ι →₀ ℕ) :
    Module.finrank k (gradedPiece D c ν) = Module.finrank k (gradedPiece D c₁ ν) := by
  obtain ⟨E, -, hE⟩ := exists_linearEquiv_twist hu hsym hc
  rw [← hE ν, E.finrank_map_eq]

end TauCeti.SerrePresentation
