/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

import TauCeti.Algebra.BigOperators.Group.List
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

/-- If `Pᵢ` sends `θⱼ` to `σᵢⱼ θⱼ`, then moving `Pᵢ` past the left multiplication by `θⱼ` gives the
factor `σᵢⱼ`. -/
private theorem toLinearMap_mul_mulLeft_generator {σ : ι → ι → k}
    {P : ι → HalfSerre D c →ₐ[k] HalfSerre D c}
    (hP : ∀ i j, P i (generator D c j) = σ i j • generator D c j) (i j : ι) :
    (P i).toLinearMap * LinearMap.mulLeft k (generator D c j) =
      σ i j • (LinearMap.mulLeft k (generator D c j) * (P i).toLinearMap) := by
  refine LinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, map_mul, hP, smul_mul_assoc]

/-- Let `Rᵢ` commute with each other and let `Rᵢ Lⱼ = σᵢⱼ Lⱼ Rᵢ`. If `v² = σⱼᵢ² = σᵢᵢ = 1`,
`σᵢⱼ σⱼᵢ = v^(-aᵢⱼ)` and `c(n) = v^(n(n - 1)/2) c₁(n)`, then for `i ≠ j` the Serre polynomial with
coefficients `c₁` of the products `Lₗ Rₗ` is a multiple of the one with coefficients `c` of the
`Lₗ`. -/
private theorem serreSumWithCoefficients_mul {A : Type*} [Semiring A] [Algebra k A] {L R : ι → A}
    {σ : ι → ι → k} (hRR : ∀ i j, Commute (R i) (R j))
    (hRL : ∀ i j, R i * L j = σ i j • (L j * R i)) {v : k} (hv : v ^ 2 = 1) {b b₁ : ℕ → k}
    (hb : ∀ n, b n = v ^ n.choose 2 * b₁ n) {i j : ι} (hij : i ≠ j) (hσ1 : σ i i = 1)
    (hσ2 : σ j i ^ 2 = 1) (hσ : σ i j * σ j i = v ^ (-D.cartan i j).toNat) :
    serreSumWithCoefficients D b₁ (fun l => L l * R l) i j =
      (σ j i ^ D.serreLength i j * v ^ (D.serreLength i j).choose 2) •
        (serreSumWithCoefficients D b L i j * (R j * R i ^ D.serreLength i j)) := by
  -- The factor of the word `iʳ j iˢ`.
  have hpair (r s : ℕ) : (List.replicate r i ++ j :: List.replicate s i).pairProd σ =
      σ i j ^ r * σ j i ^ s := by
    have h (s : ℕ) : (List.replicate s i).pairProd σ = 1 := by
      induction s with
      | zero => simp
      | succ s ih => simp [List.replicate_succ, ih, hσ1]
    induction r with
    | zero => simp [h]
    | succ r ih => simp [List.replicate_succ, ih, hσ1, pow_succ', mul_assoc]
  rw [serreSumWithCoefficients_def, serreSumWithCoefficients_def, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ D.serreLength i j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have h1 := pow_mul_pow_sub_eq_of_mul_eq_pow (a := σ i j) hr hv hσ2 (by
    rw [hσ, D.serreLength_eq_toNat_add_one hij, Nat.add_sub_cancel])
  generalize D.serreLength i j = n at hr h1 ⊢
  have hR : R i ^ r * (R j * R i ^ (n - r)) = R j * R i ^ n := by
    rw [← mul_assoc, ((hRR i j).pow_left r).eq, mul_assoc, pow_mul_pow_sub _ hr]
  have h2 : (L i * R i) ^ r * (L j * R j) * (L i * R i) ^ (n - r) =
      (σ i j ^ r * σ j i ^ (n - r)) • (L i ^ r * L j * L i ^ (n - r) * (R j * R i ^ n)) := by
    have h := (List.replicate r i ++ j :: List.replicate (n - r) i).prod_map_mul_of_mul_eq_smul_mul
      (List.pairwise_of_forall hRL)
    simp only [List.map_append, List.map_cons, List.map_replicate, List.prod_append,
      List.prod_cons, List.prod_replicate, hpair, hR] at h
    rw [mul_assoc, h, mul_assoc (L i ^ r) (L j)]
  simp only [smul_mul_assoc, mul_smul_comm, h2, h1, hb, smul_smul]
  congr 1
  ring

/-- If `Pᵢ` sends `θⱼ` to `σᵢⱼ θⱼ`, then the operators `x ↦ θᵢ Pᵢ x` satisfy the relations with the
coefficients `c₁`, for `uᵢ² = σᵢⱼ² = σᵢᵢ = 1`, `σᵢⱼ σⱼᵢ = uᵢ^(-aᵢⱼ)` for `i ≠ j` and
`cᵢ(n) = uᵢ^(n(n - 1)/2) c₁ᵢ(n)`. -/
private theorem serreSumWithCoefficients_twist (hu : ∀ i, u i ^ 2 = 1)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) {σ : ι → ι → k} (hσ1 : ∀ i, σ i i = 1)
    (hσ2 : ∀ i j, σ i j ^ 2 = 1)
    (hσ : ∀ i j, i ≠ j → σ i j * σ j i = u i ^ (-D.cartan i j).toNat)
    {P : ι → HalfSerre D c →ₐ[k] HalfSerre D c}
    (hP : ∀ i j, P i (generator D c j) = σ i j • generator D c j) {i j : ι} (hij : i ≠ j) :
    serreSumWithCoefficients D (c₁ i)
      (fun i => LinearMap.mulLeft k (generator D c i) * (P i).toLinearMap) i j = 0 := by
  have hPP (i j : ι) : Commute (P i).toLinearMap (P j).toLinearMap := by
    have h : P i * P j = P j * P i := algHom_ext D c fun a => by
      simp only [AlgHom.mul_apply, hP, map_smul, smul_comm (σ i a)]
    exact congrArg AlgHom.toLinearMap h
  have hL : serreSumWithCoefficients D (c i)
      (fun l => LinearMap.mulLeft k (generator D c l)) i j = 0 :=
    (map_serreSumWithCoefficients (Algebra.lmul k (HalfSerre D c)) D (c i) (generator D c) i
      j).symm.trans (by rw [serreSumWithCoefficients_generator D c hij, map_zero])
  rw [serreSumWithCoefficients_mul hPP (toLinearMap_mul_mulLeft_generator hP) (hu i) (hc i) hij
    (hσ1 i) (hσ2 j i) (hσ i j hij), hL, zero_mul, smul_zero]

/-- One direction of the equivalence, for given signs `σ`: if `uᵢ² = σᵢⱼ² = σᵢᵢ = 1` and
`σᵢⱼ σⱼᵢ = uᵢ^(-aᵢⱼ)` for `i ≠ j`, there is a linear map from the Serre algebra with coefficients
`c₁ᵢ(n)` to the one with coefficients `uᵢ^(n(n - 1)/2) c₁ᵢ(n)` that multiplies each word
`i₁, …, iₙ` by the product of the `σ iₚ iₛ` with `p < s`. -/
private theorem exists_linearMap_pairProd (hu : ∀ i, u i ^ 2 = 1)
    (hc : ∀ i n, c i n = u i ^ n.choose 2 * c₁ i n) {σ : ι → ι → k} (hσ1 : ∀ i, σ i i = 1)
    (hσ2 : ∀ i j, σ i j ^ 2 = 1)
    (hσ : ∀ i j, i ≠ j → σ i j * σ j i = u i ^ (-D.cartan i j).toNat) :
    ∃ E : HalfSerre D c₁ →ₗ[k] HalfSerre D c, ∀ l : List ι,
      E (l.map (generator D c₁)).prod = l.pairProd σ • (l.map (generator D c)).prod := by
  let P (i : ι) : HalfSerre D c →ₐ[k] HalfSerre D c :=
    lift D c (fun j => σ i j • generator D c j) fun a b hab => by
      rw [serreSumWithCoefficients_smul, serreSumWithCoefficients_generator D c hab, smul_zero]
  have hP (i j : ι) : P i (generator D c j) = σ i j • generator D c j := lift_generator _ _ _ _ j
  let Ψ : HalfSerre D c₁ →ₐ[k] Module.End k (HalfSerre D c) :=
    lift D c₁ _ fun _ _ hij => serreSumWithCoefficients_twist hu hc hσ1 hσ2 hσ hP hij
  have hΨ (l : List ι) : Ψ (l.map (generator D c₁)).prod =
      (l.map fun i => LinearMap.mulLeft k (generator D c i) * (P i).toLinearMap).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => lift_generator _ _ _ _ i)
  have hL (l : List ι) : (l.map fun i => LinearMap.mulLeft k (generator D c i)).prod =
      LinearMap.mulLeft k (l.map (generator D c)).prod := by
    refine Eq.trans ?_ (map_list_prod (Algebra.lmul k (HalfSerre D c)) _).symm
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => rfl)
  have hR (l : List ι) : (l.map fun i => (P i).toLinearMap).prod 1 = 1 := by
    refine List.prod_induction (fun f : Module.End k (HalfSerre D c) => f 1 = 1)
      (fun f g (hf : f 1 = 1) (hg : g 1 = 1) => show (f * g) 1 = 1 by
        rw [mul_apply_eq_comp, hg, hf]) rfl fun f hf => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    exact map_one (P i)
  refine ⟨LinearMap.applyₗ (1 : HalfSerre D c) ∘ₗ Ψ.toLinearMap, fun l => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply, hΨ,
    l.prod_map_mul_of_mul_eq_smul_mul
      (List.pairwise_of_forall (toLinearMap_mul_mulLeft_generator hP)),
    LinearMap.smul_apply, mul_apply_eq_comp, hR, hL, LinearMap.mulLeft_apply, mul_one]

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
  have ht (l : List ι) : l.pairProd σ ^ 2 = 1 := by
    simp only [List.pairProd_eq_prod_prod_Ioi, ← Finset.prod_pow, hσ2, Finset.prod_const_one]
  -- The same signs `σ` work in both directions, and the scalars of a word multiply to `1`.
  obtain ⟨E, hE⟩ := exists_linearMap_pairProd hu hc hσ1 hσ2 hσ
  obtain ⟨F, hF⟩ := exists_linearMap_pairProd hu hc' hσ1 hσ2 hσ
  have hid {c : ι → ℕ → k} (f : Module.End k (HalfSerre D c))
      (hf : ∀ l : List ι, f (l.map (generator D c)).prod = (l.map (generator D c)).prod) :
      f = LinearMap.id := by
    refine LinearMap.eqLocus_eq_top.1 (top_le_iff.1 ?_)
    rw [← iSup_gradedPiece D c]
    exact iSup_le fun ν => (GradedAlgebra.wordSpan_le_iff ν _).2 fun l _ => hf l
  refine ⟨.ofLinearMap E F (hid _ fun l => ?_) (hid _ fun l => ?_),
    fun l => ⟨l.pairProd σ, ht l, hE l⟩, fun ν => le_antisymm ?_ ?_⟩
  · rw [LinearMap.comp_apply, hF, map_smul, hE, smul_smul, ← pow_two, ht, one_smul]
  · rw [LinearMap.comp_apply, hE, map_smul, hF, smul_smul, ← pow_two, ht, one_smul]
  · refine Submodule.map_le_iff_le_comap.2 ((GradedAlgebra.wordSpan_le_iff ν _).2 fun l hl => ?_)
    have h := Submodule.smul_mem _ (l.pairProd σ)
      (GradedAlgebra.prod_mem_wordSpan_of_eq (R := k) (e := generator D c) hl)
    rwa [← hE] at h
  · refine (GradedAlgebra.wordSpan_le_iff ν _).2 fun l hl =>
      ⟨_, Submodule.smul_mem _ (l.pairProd σ) (GradedAlgebra.prod_mem_wordSpan_of_eq hl), ?_⟩
    exact (map_smul E _ _).trans (by rw [hE, smul_smul, ← pow_two, ht, one_smul])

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
