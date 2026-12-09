/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum

/-!
# The absolute bound for strongly regular graphs

A strongly regular graph with parameters `(n, k, ℓ, μ)` that is not complete and has
`0 < μ < k` satisfies `2 n ≤ f (f + 3)` and `2 n ≤ g (g + 3)`, where `f` and `g` are the
multiplicities of its restricted eigenvalues `r` and `s` (Seidel's absolute bound).

Let `A` be the real adjacency matrix and `J` the all-ones matrix. For `θ = r` and `θ' = s`, or
`θ = s` and `θ' = r`, we have `(A - θ I)(A - θ' I) = μ J`, so the columns of
`M = (A - k I)(A - θ' I) = μ J + (θ - k)(A - θ' I)` lie in the `θ`-eigenspace, of dimension `m`,
and their Gram matrix is `(θ - k)(θ - θ') M`. Its diagonal entries are all equal and its
off-diagonal entries take two values, one on edges and one on non-edges, both different from the
diagonal value. For such a family `v` in a space of dimension `m`, the polynomial functions
`y ↦ (⟪v x, y⟫ - a)(⟪v x, y⟫ - b)` are linearly independent, since `v z` separates them. After
the constant `a b` is replaced by `a b / d` times the quadratic form `⟪y, y⟫`, which agrees with
it at the points `v z`, they lie in the space of quadratic plus linear forms, of dimension
`m (m + 1) / 2 + m = m (m + 3) / 2`. We work with their coefficient vectors, indexed by the
unordered pairs and the elements of a basis.

## Main results

* `SimpleGraph.two_mul_card_le_of_isSRGWith`: Seidel's absolute bound.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §9.1.8,
  Theorem 10.6.7 and Corollary 10.6.8.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Proposition 1.3.14.
-/

public section

noncomputable section

open Finset Matrix Module TauCeti

namespace SimpleGraph

section TwoDistance

variable {ι W κ : Type*} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : ι → W)
  (β : Basis κ ℝ W)

/-- The coefficients of the quadratic part of `y ↦ (B (v x) y - a) (B (v x) y - b)` in the
coordinates of `β`, after replacing the constant `a b` by `a b / d` times `B y y`. -/
private def quadCoeff (c : ℝ) (x : ι) (i j : κ) : ℝ :=
  B (v x) (β i) * B (v x) (β j) + c * (B (β i) (β j) + B (β j) (β i))

/-- `quadCoeff` is symmetric in its two indices. -/
private lemma quadCoeff_comm (c : ℝ) (x : ι) (i j : κ) :
    quadCoeff B v β c x i j = quadCoeff B v β c x j i := by
  unfold quadCoeff
  ring

variable [Fintype κ]

/-- `B (v x) y` in the coordinates of `y`. -/
private lemma apply_eq_sum (x : ι) (y : W) :
    B (v x) y = ∑ i, β.repr y i * B (v x) (β i) := by
  conv_lhs => rw [← β.sum_repr y]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- `B y y` in the coordinates of `y`. -/
private lemma apply_self_eq_sum (y : W) :
    B y y = ∑ i, ∑ j, β.repr y i * β.repr y j * B (β i) (β j) := by
  conv_lhs => rw [← β.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- The expansion of `(B (v x) y - a) (B (v x) y - b)` in coordinates, for `B y y = d ≠ 0`. -/
private lemma mul_eq_sum {a b d : ℝ} (hd : d ≠ 0) (x : ι) {y : W} (hy : B y y = d) :
    (B (v x) y - a) * (B (v x) y - b) =
      ∑ i, ∑ j, β.repr y i * β.repr y j * quadCoeff B v β (a * b / (2 * d)) x i j -
        (a + b) * ∑ i, β.repr y i * B (v x) (β i) := by
  have h1 := apply_eq_sum B v β x y
  have h2 := apply_self_eq_sum B β y
  have h3 : ∑ i, ∑ j, β.repr y i * β.repr y j * B (β j) (β i) = B y y := by
    rw [h2]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hsq : ∑ i, ∑ j, β.repr y i * β.repr y j * (B (v x) (β i) * B (v x) (β j)) =
      B (v x) y ^ 2 := by
    rw [h1, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc (G : κ → κ → ℝ) (c : ℝ) :
      ∑ i, ∑ j, β.repr y i * β.repr y j * (c * G i j) =
        c * ∑ i, ∑ j, β.repr y i * β.repr y j * G i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [quadCoeff, mul_add, Finset.sum_add_distrib]
  rw [hsq, hc (fun i j => B (β i) (β j)), hc (fun i j => B (β j) (β i)), ← h2, h3, ← h1, hy]
  field_simp
  ring

/-- The coefficient vector of `y ↦ (B (v x) y - a) (B (v x) y - b)`, indexed by the unordered
pairs of `κ` (quadratic part) and by `κ` (linear part, up to the factor `-(a + b)`). -/
private def coeffVec (c : ℝ) (x : ι) : Sym2 κ ⊕ κ → ℝ :=
  Sum.elim (Sym2.lift ⟨quadCoeff B v β c x, quadCoeff_comm B v β c x⟩) fun i => B (v x) (β i)

omit [Fintype κ] in
/-- The coefficient vectors are linearly independent: a vanishing combination gives a vanishing
combination of the functions `y ↦ (B (v x) y - a) (B (v x) y - b)`, and the point `v z` isolates
the `z`-th coefficient. -/
private lemma linearIndependent_coeffVec [Finite ι] [Finite κ] {a b d : ℝ} (hd : d ≠ 0)
    (hda : d ≠ a) (hdb : d ≠ b) (hdiag : ∀ x, B (v x) (v x) = d)
    (hoff : ∀ x z, x ≠ z → B (v x) (v z) = a ∨ B (v x) (v z) = b) :
    LinearIndependent ℝ (coeffVec B v β (a * b / (2 * d))) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro g hg z
  have hP (i j : κ) : ∑ x, g x * quadCoeff B v β (a * b / (2 * d)) x i j = 0 := by
    simpa [coeffVec] using congr_fun hg (Sum.inl s(i, j))
  have hL (i : κ) : ∑ x, g x * B (v x) (β i) = 0 := by
    simpa [coeffVec] using congr_fun hg (Sum.inr i)
  have key : ∑ x, g x * ((B (v x) (v z) - a) * (B (v x) (v z) - b)) = 0 := by
    calc _ = ∑ i, ∑ j, β.repr (v z) i * β.repr (v z) j *
              ∑ x, g x * quadCoeff B v β (a * b / (2 * d)) x i j -
            (a + b) * ∑ i, β.repr (v z) i * ∑ x, g x * B (v x) (β i) := by
          simp only [mul_eq_sum B v β hd _ (hdiag z), mul_sub, Finset.sum_sub_distrib,
            Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by simp [hP, hL]
  rw [Finset.sum_eq_single z (fun x _ hxz => by rcases hoff x z hxz with h | h <;> simp [h])
    (fun h => absurd (Finset.mem_univ z) h), hdiag z] at key
  exact (mul_eq_zero.1 key).resolve_right (mul_ne_zero (sub_ne_zero.2 hda) (sub_ne_zero.2 hdb))

variable [Fintype ι] [FiniteDimensional ℝ W]

/-- A family of `N` vectors in a real vector space of dimension `m` on which a bilinear form `B`
takes the value `d ≠ 0` on the diagonal and one of two values `a, b ≠ d` off the diagonal has
`2 N ≤ m (m + 3)`. -/
private lemma two_mul_card_le_of_bilin {a b d : ℝ} (hd : d ≠ 0) (hda : d ≠ a) (hdb : d ≠ b)
    (hdiag : ∀ x, B (v x) (v x) = d)
    (hoff : ∀ x z, x ≠ z → B (v x) (v z) = a ∨ B (v x) (v z) = b) :
    2 * Fintype.card ι ≤ finrank ℝ W * (finrank ℝ W + 3) := by
  have h := (linearIndependent_coeffVec B v (Module.finBasis ℝ W) hd hda hdb hdiag
    hoff).fintype_card_le_finrank
  rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Sym2.card, Fintype.card_fin] at h
  have h2 : 2 * (finrank ℝ W + 1).choose 2 = finrank ℝ W * (finrank ℝ W + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (finrank ℝ W + 1)]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
  nlinarith

end TwoDistance

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {θ θ' μ : ℝ}

/-- If `(A - θ I)(A - θ' I) = μ J`, the columns of `(A - k I)(A - θ' I)` are `θ`-eigenvectors. -/
private lemma adjMatrix_mul_eq_smul (hreg : G.IsRegularOfDegree k)
    (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) = μ • Matrix.of (fun _ _ ↦ 1)) :
    G.adjMatrix ℝ * ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) =
      θ • ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) := by
  set A := G.adjMatrix ℝ
  have hcomm : (A - θ • 1) * ((A - (k : ℝ) • 1) * (A - θ' • 1)) =
      (A - (k : ℝ) • 1) * ((A - θ • 1) * (A - θ' • 1)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [hθ, mul_smul_comm, hreg.adjMatrix_sub_smul_one_mul_of_one, smul_zero, sub_mul,
    smul_mul_assoc, one_mul, sub_eq_zero] at hcomm
  exact hcomm

/-- The matrix `M = (A - k I)(A - θ' I)` satisfies `M² = (θ - k)(θ - θ') M`. -/
private lemma mul_self_eq_smul (hreg : G.IsRegularOfDegree k)
    (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) = μ • Matrix.of (fun _ _ ↦ 1)) :
    ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) *
        ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) =
      ((θ - k) * (θ - θ')) • ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) := by
  have hAM := adjMatrix_mul_eq_smul hreg hθ
  rw [Matrix.mul_assoc (G.adjMatrix ℝ - (k : ℝ) • 1) (G.adjMatrix ℝ - θ' • 1)]
  set M := (G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)
  have h1 : (G.adjMatrix ℝ - θ' • 1) * M = (θ - θ') • M := by
    rw [sub_mul, smul_mul_assoc, one_mul, hAM, sub_smul]
  rw [h1, mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, hAM, ← sub_smul, smul_smul, mul_comm]

/-- The entries of `(A - k I)(A - θ' I) = μ J + (θ - k)(A - θ' I)`. -/
private lemma mul_apply_eq (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) =
    μ • Matrix.of (fun _ _ ↦ 1)) (x z : V) :
    ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) x z =
      μ + (θ - k) * (G.adjMatrix ℝ x z - θ' * (1 : Matrix V V ℝ) x z) := by
  have hM : (G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1) =
      μ • Matrix.of (fun _ _ ↦ 1) + (θ - k) • (G.adjMatrix ℝ - θ' • 1) := by
    rw [← hθ]
    simp only [sub_mul, smul_mul_assoc, one_mul]
    module
  rw [hM]
  simp

/-- The bound `2 n ≤ m (m + 3)` for the multiplicity `m` of an eigenvalue `θ` of a regular graph
with `(A - θ I)(A - θ' I) = μ J`, under the nondegeneracy conditions of the Gram matrix. -/
private lemma two_mul_card_le_of_mul_eq (hreg : G.IsRegularOfDegree k)
    (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) = μ • Matrix.of (fun _ _ ↦ 1))
    (hθk : θ ≠ k) (hθθ' : θ ≠ θ') (h0 : θ' ≠ 0) (h1 : θ' ≠ -1) (hμ : (θ - k) * θ' ≠ μ) :
    2 * Fintype.card V ≤ G.adjEigenMultiplicity θ * (G.adjEigenMultiplicity θ + 3) := by
  have hAM := adjMatrix_mul_eq_smul hreg hθ
  have hMM := mul_self_eq_smul hreg hθ
  have hent := mul_apply_eq (k := k) hθ
  set M := (G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)
  set W := Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin θ
  let v : V → W := fun x => ⟨M *ᵥ Pi.single x 1, by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVec_mulVec, hAM, smul_mulVec]⟩
  let B := (dotProductBilin ℝ ℝ).compl₁₂ W.subtype W.subtype
  set c := (θ - k) * (θ - θ')
  have hB (x z : V) : B (v x) (v z) = c * M x z := by
    have := congr_fun₂ hMM x z
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]
    simp only [B, v, LinearMap.compl₁₂_apply, Submodule.subtype_apply, dotProductBilin_apply_apply,
      mulVec_single_one, dotProduct, col_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases eq_or_ne x w with rfl | hxw
    · rfl
    rw [hent w x, hent x w, one_apply_ne hxw, one_apply_ne hxw.symm,
      (G.isSymm_adjMatrix (α := ℝ)).apply x w]
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.2 hθk) (sub_ne_zero.2 hθθ')
  rw [adjEigenMultiplicity_def]
  refine two_mul_card_le_of_bilin B v (d := c * (μ - (θ - k) * θ')) (a := c * (μ + (θ - k)))
    (b := c * μ) (mul_ne_zero hc (sub_ne_zero.2 hμ.symm)) (fun h => h1 ?_) (fun h => h0 ?_)
    (fun x => by
      rw [hB, hent x x]
      simp only [adjMatrix_apply, SimpleGraph.irrefl, ite_false, one_apply_eq]
      ring) (fun x z hxz => ?_)
  · have h := mul_left_cancel₀ hc h
    have : (θ - k) * (θ' + 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hθk)]
  · have h := mul_left_cancel₀ hc h
    have : (θ - k) * θ' = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hθk)
  · by_cases hadj : G.Adj x z
    · exact Or.inl (by simp [hB, hent, hadj, hxz])
    · exact Or.inr (by simp [hB, hent, hadj, hxz])

end Graph

variable {V : Type*} [Fintype V]

/-- **Seidel's absolute bound.** For a strongly regular graph with parameters `(n, k, ℓ, μ)` that
is not complete and has `0 < μ < k`, the multiplicities `f` of `r` and `g` of `s` satisfy
`2 n ≤ f (f + 3)` and `2 n ≤ g (g + 3)`. -/
theorem two_mul_card_le_of_isSRGWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hμk : μ < k) (hG : G ≠ ⊤) :
    2 * n ≤ adjEigenMultiplicity G (srgEigenvalueR k ℓ μ) *
        (adjEigenMultiplicity G (srgEigenvalueR k ℓ μ) + 3) ∧
      2 * n ≤ adjEigenMultiplicity G (srgEigenvalueS k ℓ μ) *
        (adjEigenMultiplicity G (srgEigenvalueS k ℓ μ) + 3) := by
  classical
  have hbot := h.ne_bot hμ hG
  have hΔ := srgDiscriminant_nonneg (ℓ := ℓ) hμk.le
  have hrs := h.adjMatrix_sub_srgEigenvalueR_mul_sub_srgEigenvalueS hΔ
  have hsr : (G.adjMatrix ℝ - srgEigenvalueS k ℓ μ • 1) *
      (G.adjMatrix ℝ - srgEigenvalueR k ℓ μ • 1) = (μ : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    rw [← hrs]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  have hlt := h.srgEigenvalueS_lt_srgEigenvalueR hG hbot
  have hrk := h.srgEigenvalueR_lt hμ hbot
  have hprod := srgEigenvalueR_mul_srgEigenvalueS hΔ
  have hk : (μ : ℝ) < k := by exact_mod_cast hμk
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hr : 0 < srgEigenvalueR k ℓ μ := by nlinarith
  have hs : srgEigenvalueS k ℓ μ < 0 := by nlinarith
  -- `s = -1` would force `ℓ = k - 1`, hence `n = k + 1`, but a noncomplete graph has more vertices.
  have hs1 : srgEigenvalueS k ℓ μ ≠ -1 := by
    intro hs1
    have hq := (sq_eq_iff_eq_srgEigenvalueR_or_eq_srgEigenvalueS hΔ).2 (Or.inr rfl)
    rw [hs1] at hq
    obtain ⟨u, -, -, -⟩ := ne_top_iff_exists_not_adj.1 hG
    have hp := h.param_eq_cast (R := ℝ) (h.card ▸ Fintype.card_pos_iff.2 ⟨u⟩)
    have h2 := h.two_mul_sub_add_two_le_of_ne_top hG
    have : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
    nlinarith
  rw [← h.card]
  constructor
  · refine two_mul_card_le_of_mul_eq h.regular hrs hrk.ne hlt.ne' hs.ne hs1 fun he => hs1 ?_
    have : (k : ℝ) * (1 + srgEigenvalueS k ℓ μ) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (by linarith : (0 : ℝ) < k).ne']
  · refine two_mul_card_le_of_mul_eq h.regular hsr (hlt.trans hrk).ne hlt.ne hr.ne'
      (by linarith) fun he => ?_
    nlinarith

end SimpleGraph
