/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.HasLawExists
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Probability.RandomProjection.Gaussian

/-!
# The Johnson–Lindenstrauss lemma for a finite set of points

Let `x : ι → n → ℝ` be finitely many points of `ℝ^d`. This file deduces, from a bound on the
probability that a random matrix distorts the squared length of one vector, the classical
Johnson–Lindenstrauss lemma: a linear map to a space of dimension of order `log N / ε²` keeps all
squared distances between `N` points within a factor `[1 - ε, 1 + ε]`.

* `TauCeti.Probability.measureReal_exists_jl_deviation_le` is the union bound: if, for every pair
  of points, the sketch `R(xᵢ - xⱼ) / √k` of a random `k × d` matrix `R` distorts the squared
  distance `‖xᵢ - xⱼ‖²` by more than `ε ‖xᵢ - xⱼ‖²` with probability at most `c`, then some pair is
  so distorted with probability at most `(N choose 2) c`. Only unordered pairs of distinct points
  count, since the event for `(i, j)` is that for `(j, i)` and is empty for `i = j`. The
  hypothesis may come from any entry law with a distributional Johnson–Lindenstrauss bound.
* `TauCeti.Probability.exists_jl_embedding` is the Johnson–Lindenstrauss lemma itself: for
  `ε > 0` and `k ≥ 4 log N / g(ε)`, where `g(ε) = ε² / 2 - ε³ / 3`, some `k × d` matrix `L`
  satisfies `(1 - ε) ‖xᵢ - xⱼ‖² ≤ ‖L(xᵢ - xⱼ)‖² ≤ (1 + ε) ‖xᵢ - xⱼ‖²` for all `i`, `j`. For
  `0 < ε < 1` it is a scaled outcome `R / √k` of a matrix with independent standard Gaussian
  entries: by the distributional lemma `TauCeti.Probability.gaussian_jl_tail` each pair fails with
  probability at most `2 exp (-k g(ε) / 2) ≤ 2 / N²`, so some pair fails with probability at most
  `N (N - 1) / N² < 1`. For `ε ≥ 1` the zero matrix works.

Squared Euclidean norms are written `v ⬝ᵥ v`. The points are indexed by a finite type `ι`, the
rows of the matrices by a finite type `m` and the coordinates by a finite type `n`. In the prose,
`N = Fintype.card ι` is the number of points, `k = Fintype.card m` the number of rows and
`d = Fintype.card n` the dimension of the ambient space, so a `k × d` matrix is a `Matrix m n ℝ`.

## References

* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures and Algorithms 22 (2003), 60–65, Theorem 2.1 (p. 61) for `0 < ε < 1`, with
  the same union bound over pairs. Dasgupta and Gupta project onto a uniformly random subspace;
  here the projection is a Gaussian matrix.
* W. B. Johnson and J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert space*,
  Contemporary Mathematics 26 (1984), 189–206.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix

namespace TauCeti.Probability

variable {Ω ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- The deviation event of a random matrix `R` at `y` is the same for `-y` as for `y`. -/
private lemma jl_deviation_neg (R : Matrix m n ℝ) (ε : ℝ) (y : n → ℝ) :
    (ε * (-y ⬝ᵥ -y) < |(Fintype.card m : ℝ)⁻¹ * ((R *ᵥ -y) ⬝ᵥ (R *ᵥ -y)) - -y ⬝ᵥ -y|) ↔
      ε * (y ⬝ᵥ y) < |(Fintype.card m : ℝ)⁻¹ * ((R *ᵥ y) ⬝ᵥ (R *ᵥ y)) - y ⬝ᵥ y| := by
  simp [Matrix.mulVec_neg]

/-- **The union bound for a Johnson–Lindenstrauss sketch of a finite set.** Let `R` be a random
`k × d` matrix and `x : ι → n → ℝ` a family of `N = Fintype.card ι` points of `ℝ^d`, where
`k = Fintype.card m` and `d = Fintype.card n`. If, for every pair of points, the squared
length `‖R(xᵢ - xⱼ)‖² / k` of the sketch of their difference differs from `‖xᵢ - xⱼ‖²` by more
than `ε ‖xᵢ - xⱼ‖²` with probability at most `c`, then this happens for some pair with
probability at most `(N choose 2) c`. -/
theorem measureReal_exists_jl_deviation_le [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → Matrix m n ℝ} (x : ι → n → ℝ) {ε c : ℝ}
    (htail : ∀ i j, μ.real {ω | ε * ((x i - x j) ⬝ᵥ (x i - x j)) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ (x i - x j)) ⬝ᵥ (R ω *ᵥ (x i - x j))) -
          (x i - x j) ⬝ᵥ (x i - x j)|} ≤ c) :
    μ.real {ω | ∃ i j, ε * ((x i - x j) ⬝ᵥ (x i - x j)) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ (x i - x j)) ⬝ᵥ (R ω *ᵥ (x i - x j))) -
          (x i - x j) ⬝ᵥ (x i - x j)|} ≤ (Fintype.card ι).choose 2 * c := by
  classical
  -- Order the points, so as to sum over unordered pairs `i < j`.
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  set E : ι × ι → Set Ω := fun p ↦ {ω | ε * ((x p.1 - x p.2) ⬝ᵥ (x p.1 - x p.2)) <
    |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ (x p.1 - x p.2)) ⬝ᵥ (R ω *ᵥ (x p.1 - x p.2))) -
      (x p.1 - x p.2) ⬝ᵥ (x p.1 - x p.2)|}
  -- The event for `(i, j)` is that for `(j, i)`, and it is empty for `i = j`.
  have heq : {ω | ∃ i j, ω ∈ E (i, j)} = ⋃ p ∈ ({p | p.1 < p.2} : Finset (ι × ι)), E p := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_filter_univ, mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, j, hij⟩ ↦ ?_, fun ⟨p, _, hp⟩ ↦ ⟨p.1, p.2, hp⟩⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨(i, j), h, hij⟩
    · simp [E] at hij
    · refine ⟨(j, i), h, ?_⟩
      simp only [E, mem_ofPred_eq] at hij ⊢
      rw [← neg_sub] at hij
      exact (jl_deviation_neg (R ω) ε (x j - x i)).1 hij
  -- The event of the statement is `{ω | ∃ i j, ω ∈ E (i, j)}` by definition.
  calc _ = μ.real {ω | ∃ i j, ω ∈ E (i, j)} := rfl
    _ = μ.real (⋃ p ∈ ({p | p.1 < p.2} : Finset (ι × ι)), E p) := by rw [heq]
    _ ≤ ∑ p ∈ ({p | p.1 < p.2} : Finset (ι × ι)), μ.real (E p) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ({p | p.1 < p.2} : Finset (ι × ι)).card • c :=
        Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ htail p.1 p.2
    _ = (Fintype.card ι).choose 2 * c := by
        rw [Fintype.card_product_filter_lt, nsmul_eq_mul]

/-- For `N` points and `k g ≥ 4 log N`, the union bound `(N choose 2) · 2 exp (-k g / 2)` is
below `1`. -/
private lemma choose_two_mul_exp_lt_one {N : ℕ} {k g : ℝ} (hk : 4 * log N ≤ k * g) :
    (N.choose 2 : ℝ) * (2 * exp (-k * g / 2)) < 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- `exp (-k g / 2) ≤ exp (-2 log N) = 1 / N²`.
  have hexp : exp (-k * g / 2) ≤ ((N : ℝ) ^ 2)⁻¹ := by
    rw [← exp_log (pow_pos hN' 2), ← exp_neg, log_pow, exp_le_exp]
    push_cast
    linarith
  calc (N.choose 2 : ℝ) * (2 * exp (-k * g / 2))
      ≤ N * (N - 1) / 2 * (2 * ((N : ℝ) ^ 2)⁻¹) := by
        rw [Nat.cast_choose_two]
        gcongr
        nlinarith [show (1 : ℝ) ≤ N from Nat.one_le_cast.2 hN]
    _ = (N - 1) / N := by field_simp
    _ < 1 := by rw [div_lt_one hN']; linarith

/-- **The Johnson–Lindenstrauss lemma.** For `N = Fintype.card ι` points `x : ι → n → ℝ` of
`ℝ^d`, where `d = Fintype.card n`, every `ε > 0` and every `k = Fintype.card m` with
`k ≥ 4 log N / (ε² / 2 - ε³ / 3)`, some `k × d` matrix `L : Matrix m n ℝ` keeps every squared
distance between the points within the factor `[1 - ε, 1 + ε]`:
`(1 - ε) ‖xᵢ - xⱼ‖² ≤ ‖L(xᵢ - xⱼ)‖² ≤ (1 + ε) ‖xᵢ - xⱼ‖²` for all `i`, `j`. -/
theorem exists_jl_embedding (x : ι → n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hk : 4 * log (Fintype.card ι) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ Fintype.card m) :
    ∃ L : Matrix m n ℝ, ∀ i j,
      (1 - ε) * ((x i - x j) ⬝ᵥ (x i - x j)) ≤ (L *ᵥ (x i - x j)) ⬝ᵥ (L *ᵥ (x i - x j)) ∧
      (L *ᵥ (x i - x j)) ⬝ᵥ (L *ᵥ (x i - x j)) ≤ (1 + ε) * ((x i - x j) ⬝ᵥ (x i - x j)) := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · -- For `ε ≥ 1` the zero matrix works, since `1 - ε ≤ 0`.
    refine ⟨0, fun i j ↦ ?_⟩
    have := Matrix.dotProduct_self_nonneg (x i - x j)
    simp only [Matrix.zero_mulVec, dotProduct_zero]
    constructor <;> nlinarith
  -- For `0 < ε < 1`, take a matrix `R` with independent standard Gaussian entries.
  obtain ⟨Ω, _, μ, X, -, hlaw, hind, _⟩ := exists_iid (m × n) (gaussianReal 0 1)
  -- The entries `R ω p.1 p.2` of `R` are `X p ω`, by `Matrix.of_apply` and `Prod.mk.eta`, which
  -- hold definitionally, so `hind` and `hlaw` apply to `R` as they stand.
  set R : Ω → Matrix m n ℝ := fun ω ↦ Matrix.of fun i j ↦ X (i, j) ω
  set k : ℝ := (Fintype.card m : ℝ)
  have hg : 0 < ε ^ 2 / 2 - ε ^ 3 / 3 := by nlinarith [pow_pos hε 2]
  -- Some pair is distorted with probability less than `1`.
  have hbad := measureReal_exists_jl_deviation_le (R := R) (μ := μ) x
    (c := 2 * exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2))
    fun i j ↦ gaussian_jl_tail (x i - x j) hε.le hind hlaw
  have hlt := hbad.trans_lt (choose_two_mul_exp_lt_one ((div_le_iff₀ hg).1 hk))
  -- So some outcome `R ω` distorts no pair, and `L = R ω / √k` works.
  obtain ⟨ω, hω⟩ := nonempty_compl.2 <| ne_of_apply_ne μ.real (hlt.trans_eq probReal_univ.symm).ne
  refine ⟨(√k)⁻¹ • R ω, fun i j ↦ ?_⟩
  have hL : ((√k)⁻¹ • R ω) *ᵥ (x i - x j) ⬝ᵥ ((√k)⁻¹ • R ω) *ᵥ (x i - x j) =
      k⁻¹ * ((R ω *ᵥ (x i - x j)) ⬝ᵥ (R ω *ᵥ (x i - x j))) := by
    simp only [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_lt] at hω
  rw [hL]
  constructor <;> linarith [abs_le.1 (hω i j)]

end TauCeti.Probability
