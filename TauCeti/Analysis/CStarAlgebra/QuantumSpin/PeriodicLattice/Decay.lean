/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.PeriodicLattice.LocalDecomposition
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Decay estimates, cutoff scales, and interaction conversion for periodic local decompositions

This module provides uniform cutoff scale inequalities on `(ℤ / Lℤ)^D`, equips
`TauCeti.QuantumSpin.LocalDecomposition` with the `(J, μ, α)`-decay predicate
`TauCeti.QuantumSpin.LocalDecomposition.IsDecaying`, and proves its quantitative locality bounds.
These estimates control truncation tail errors and collar-padding growth, and provide explicit
per-site weighted interaction sums (uniform in the site `u` and region `B`, written as finite sums
over `1 ≤ r ≤ L`) used in finite-volume Lieb–Robinson bounds. Uniformity in `L` requires those
finite sums to remain bounded (for example, `α > 2 * D + 1` at matched rate `ν = μ`, or any `α`
when `0 ≤ ν < μ`); only the single-scale bound is `L`-independent as stated.

* Uniform scale inequalities (`TauCeti.QuantumSpin.add_two_lt_of_le_mul`,
  `TauCeti.QuantumSpin.div_two_lt_floor_sub_two`) ensuring proper collars in positive dimension
  `1 ≤ D` (see `TauCeti.periodicCollar_ssubset_univ`) and linear lower bounds after rounding down
  (for the unshifted half-floor bound, see Mathlib's `Nat.div_two_lt_floor`).
* Decay for single-cube decompositions (`isDecaying_single`) and closure of `IsDecaying` under
  linear operations (including real and complex scalar multiplication), `star`,
  Hermitian/skew-Hermitian parts, label filtering (`filter`), region restriction, truncation, and
  tail.
* The one-site collar padding estimate `IsDecaying.padOneCollar` (BHM Lemma 4.3).
* The exponential-to-polynomial decay trade-off `IsDecaying.sub_rate_add_degree` and its
  degree-increment specialization `IsDecaying.degree_add` (BHM Lemma 4.2).
* The general scale-wise region norm bound `norm_toLocalMatrix_le_sum_of_norm_le`, finite-sum and
  exponential cutoff tail bounds for local regions (`IsDecaying.norm_toLocalMatrix_tail_le_sum`,
  `IsDecaying.norm_toLocalMatrix_tail_le`, `IsDecaying.norm_toLocalMatrix_le_sum`), and their
  full-volume specializations (`IsDecaying.norm_toMatrix_tail_le_sum`,
  `IsDecaying.norm_toMatrix_tail_le`, `IsDecaying.norm_toMatrix_le_sum`).
* Conversion of a Hermitian decomposition over any `AddCommMonoid` with `StarAddMonoid` to a
  `TauCeti.QuantumSpin.Interaction` (`toInteraction`), with per-site weighted sum bounds over `ℂ`
  uniform in the site `u` and region `B` (as explicit finite sums over `1 ≤ r ≤ L`, plus the
  `L`-independent single-scale bound) for general weights, general diameter-like bounds, and
  periodic `ℓ∞` and `ℓ¹` diameters.
* Existence of nonzero Hermitian and skew-Hermitian `(exp μ, μ, α)`-decaying decompositions.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §§4.1–4.2 (Definitions
  4.1–4.2 and Lemmas 4.2–4.3, pp. 18–20) and §7.2 ((7.12)–(7.17), p. 37).
-/

public section

noncomputable section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

namespace TauCeti.QuantumSpin

/-! ### Uniform cutoff scale inequalities -/

section Scale

/-- If `c ≤ 1 / 4`, `3 ≤ L`, and `r ≤ c * L`, then `r + 2 < L`, ensuring that when `1 ≤ D` a
one-site collar around an `r`-cube remains a proper block of the torus (see
`TauCeti.periodicCollar_ssubset_univ`). -/
theorem add_two_lt_of_le_mul {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {r L : ℕ} {c : K} (hc : c ≤ 1 / 4) (hL : 3 ≤ L)
    (hr : (r : K) ≤ c * L) : r + 2 < L := by
  have hL' : (3 : K) ≤ L := by exact_mod_cast hL
  have hmul : c * (L : K) ≤ (1 / 4 : K) * L := mul_le_mul_of_nonneg_right hc L.cast_nonneg
  exact_mod_cast (by linarith : (r : K) + 2 < L)

/-- If `5 ≤ x`, rounding `x` down and subtracting a two-site collar margin still retains more than
half its size: `x / 2 < ⌊x⌋₊ - 2`. -/
theorem div_two_lt_floor_sub_two {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    [FloorSemiring K] {x : K} (hx : 5 ≤ x) :
    x / 2 < ((⌊x⌋₊ - 2 : ℕ) : K) := by
  have h1 : x - 1 < (⌊x⌋₊ : K) := Nat.sub_one_lt_floor x
  have h2 : 5 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h2' : (5 : K) ≤ (⌊x⌋₊ : K) := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  linarith

end Scale

namespace LocalDecomposition

/-! ### Conversion to `QuantumSpin.Interaction` -/

section ToInteraction

variable {R S : Type*} {D L : ℕ} [NeZero L] [AddCommMonoid R] [StarAddMonoid R]

/-- Sum the labelled Hermitian terms sharing the same support set `Z` to form a
`QuantumSpin.Interaction` on `(ℤ / Lℤ)^D`. -/
def toInteraction (O : LocalDecomposition R D L S) (hO : O.IsHermitian) :
    Interaction R (Fin D → ZMod L) S where
  toFun Z :=
    ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
      if h : periodicCube D L r.val x = Z then
        h ▸ O.term r.val (Finset.mem_Icc.1 r.property).1
          (Finset.mem_Icc.1 r.property).2 x
      else 0
  isHermitian' Z := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    refine isSelfAdjoint_sum _ fun r _ => isSelfAdjoint_sum _ fun x _ => ?_
    split_ifs with h
    · subst h
      exact (isHermitian_iff.1 hO r.val _ _ x).isSelfAdjoint
    · exact IsSelfAdjoint.zero _
  apply_empty' := by
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x _ => ?_
    have hne : periodicCube D L r.val x ≠ ∅ :=
      (periodicCube_nonempty (Finset.mem_Icc.1 r.property).1 x).ne_empty
    simp [hne]

theorem toInteraction_apply (O : LocalDecomposition R D L S) (hO : O.IsHermitian)
    (Z : Finset (Fin D → ZMod L)) :
    O.toInteraction hO Z =
      ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
        if h : periodicCube D L r.val x = Z then
          h ▸ O.term r.val (Finset.mem_Icc.1 r.property).1
            (Finset.mem_Icc.1 r.property).2 x
        else 0 :=
  (rfl)

/-- Restricting `O` to a region `B` retains `O.toInteraction hO Z` on supports `Z ⊆ B` and sets
all other interaction terms to `0`. -/
theorem toInteraction_restrict (O : LocalDecomposition R D L S) (hO : O.IsHermitian)
    (B Z : Finset (Fin D → ZMod L)) :
    (O.restrict B).toInteraction (hO.restrict B) Z =
      if Z ⊆ B then O.toInteraction hO Z else 0 := by
  by_cases hZB : Z ⊆ B
  · rw [ite_eq_left hZB, toInteraction_apply, toInteraction_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : periodicCube D L r.val x = Z
    · subst h
      simp [hZB]
    · simp [h]
  · rw [ite_eq_right hZB, toInteraction_apply]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h : periodicCube D L r.val x = Z
    · subst h
      simp [hZB]
    · simp [h]

end ToInteraction

section LocalHamiltonianToInteraction

variable {R S : Type*} {D L : ℕ} [NeZero L] [CommSemiring R] [StarRing R]
  [Fintype S] [DecidableEq S]

/-- The local Hamiltonian of `O.toInteraction hO` on a region `B` agrees with the local operator
sum `O.toLocalMatrix B`. -/
theorem localHamiltonian_toInteraction (O : LocalDecomposition R D L S) (hO : O.IsHermitian)
    (B : Finset (Fin D → ZMod L)) :
    (O.toInteraction hO).localHamiltonian B = O.toLocalMatrix B := by
  rw [Interaction.localHamiltonian_def, toLocalMatrix_def]
  simp_rw [toInteraction_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hB : periodicCube D L r.val x ⊆ B
  · rw [dite_eq_left hB,
      Finset.sum_eq_single ⟨periodicCube D L r.val x, Finset.mem_powerset.2 hB⟩]
    · simp
    · intro Z _ hZ
      have hne : periodicCube D L r.val x ≠ Z.val := fun h => hZ (Subtype.ext h.symm)
      simp [hne]
    · simp
  · rw [dite_eq_right hB]
    refine Finset.sum_eq_zero fun Z _ => ?_
    have hne : periodicCube D L r.val x ≠ Z.val := fun h =>
      hB (h ▸ Finset.mem_powerset.1 Z.property)
    simp [hne]

/-- The full-volume Hamiltonian of `O.toInteraction hO` recovers `O.toMatrix`. -/
theorem localHamiltonian_toInteraction_univ (O : LocalDecomposition R D L S) (hO : O.IsHermitian) :
    (O.toInteraction hO).localHamiltonian Finset.univ = O.toMatrix := by
  rw [localHamiltonian_toInteraction, toLocalMatrix_univ]

end LocalHamiltonianToInteraction

/-! ### `(J, μ, α)`-decay estimates -/

section Decay

variable {S : Type*} {D L : ℕ} [NeZero L] [Fintype S] [DecidableEq S]

/-- A local decomposition `O` is **`(J, μ, α)`-decaying** when every labelled term satisfies
`‖O.term r h1 hL x‖ * r ^ α * exp (μ * r) ≤ J` in the Euclidean (`ℓ²`) operator norm. -/
def IsDecaying (O : LocalDecomposition ℂ D L S) (J μ α : ℝ) : Prop :=
  ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L),
    ‖O.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r) ≤ J

/-- Restatement of `IsDecaying` in its defining weighted-product form. -/
theorem isDecaying_iff {O : LocalDecomposition ℂ D L S} {J μ α : ℝ} :
    O.IsDecaying J μ α ↔
      ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L),
        ‖O.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r) ≤ J :=
  Iff.rfl

/-- Pointwise norm form of `IsDecaying`: every term satisfies
`‖O.term r h1 hL x‖ ≤ J * r ^ (-α) * exp (-(μ * r))`. -/
theorem isDecaying_iff_norm_le {O : LocalDecomposition ℂ D L S} {J μ α : ℝ} :
    O.IsDecaying J μ α ↔
      ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L),
        ‖O.term r h1 hL x‖ ≤ J * (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) := by
  refine forall₄_congr fun r h1 hL x => ?_
  have hr : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [Real.rpow_neg hr.le, Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _),
    le_mul_inv_iff₀ (Real.rpow_pos_of_pos hr α), mul_right_comm]

theorem IsDecaying.norm_term_le {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (r : ℕ) (h1 : 1 ≤ r) (hL : r ≤ L) (x : Fin D → ZMod L) :
    ‖O.term r h1 hL x‖ ≤ J * (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) :=
  isDecaying_iff_norm_le.1 hO r h1 hL x

theorem IsDecaying.nonneg {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) : 0 ≤ J :=
  (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (by positivity)).trans
    (hO 1 le_rfl (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) 0)

theorem isDecaying_zero {J μ α : ℝ} (hJ : 0 ≤ J) :
    (0 : LocalDecomposition ℂ D L S).IsDecaying J μ α :=
  fun _ _ _ _ => by simpa using hJ

/-- A single-cube decomposition `single r₀ x₀ A` is
`(‖A‖ * r₀ ^ α * exp (μ * r₀), μ, α)`-decaying for all real `μ` and `α`. -/
theorem isDecaying_single (r₀ : ℕ) (x₀ : Fin D → ZMod L)
    (A : Matrix (periodicCube D L r₀ x₀ → S) (periodicCube D L r₀ x₀ → S) ℂ) (μ α : ℝ) :
    (single r₀ x₀ A).IsDecaying (‖A‖ * (r₀ : ℝ) ^ α * Real.exp (μ * r₀)) μ α := by
  intro r h1 hL x
  by_cases h : r = r₀ ∧ x = x₀
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [single_term_of_ne h1 hL A (not_and_or.1 h)]
    simpa using mul_nonneg (mul_nonneg (norm_nonneg A) (Real.rpow_nonneg (Nat.cast_nonneg r₀) α))
      (Real.exp_pos (μ * r₀)).le

@[simp]
theorem isDecaying_const_zero_iff_eq_zero {O : LocalDecomposition ℂ D L S} {μ α : ℝ} :
    O.IsDecaying 0 μ α ↔ O = 0 := by
  constructor
  · intro h
    ext r h1 hL x i j
    have hmat : O.term r h1 hL x = 0 :=
      norm_le_zero_iff.mp (by simpa using h.norm_term_le r h1 hL x)
    simp [hmat]
  · rintro rfl
    exact isDecaying_zero le_rfl

theorem IsDecaying.mono {O : LocalDecomposition ℂ D L S} {J₁ J₂ μ₁ μ₂ α₁ α₂ : ℝ}
    (hO : O.IsDecaying J₁ μ₁ α₁) (hJ : J₁ ≤ J₂) (hμ : μ₂ ≤ μ₁) (hα : α₂ ≤ α₁) :
    O.IsDecaying J₂ μ₂ α₂ := by
  intro r h1 hL x
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1
  have hrpow : (r : ℝ) ^ α₂ ≤ (r : ℝ) ^ α₁ := Real.rpow_le_rpow_of_exponent_le hr1 hα
  have hexp : Real.exp (μ₂ * r) ≤ Real.exp (μ₁ * r) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hμ (by positivity))
  exact ((mul_le_mul (mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)) hexp
    (by positivity) (by positivity)).trans (hO r h1 hL x)).trans hJ

theorem IsDecaying.add {O₁ O₂ : LocalDecomposition ℂ D L S} {J₁ J₂ μ α : ℝ}
    (h₁ : O₁.IsDecaying J₁ μ α) (h₂ : O₂.IsDecaying J₂ μ α) :
    (O₁ + O₂).IsDecaying (J₁ + J₂) μ α := by
  intro r h1 hL x
  rw [add_term]
  calc ‖O₁.term r h1 hL x + O₂.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r)
      ≤ (‖O₁.term r h1 hL x‖ + ‖O₂.term r h1 hL x‖) * (r : ℝ) ^ α * Real.exp (μ * r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) (by positivity)
    _ = ‖O₁.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r) +
        ‖O₂.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r) := by
          rw [add_mul, add_mul]
    _ ≤ J₁ + J₂ := add_le_add (h₁ r h1 hL x) (h₂ r h1 hL x)

theorem IsDecaying.neg {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) : (-O).IsDecaying J μ α :=
  fun r h1 hL x => by simpa [neg_term, norm_neg] using hO r h1 hL x

theorem IsDecaying.sub {O₁ O₂ : LocalDecomposition ℂ D L S} {J₁ J₂ μ α : ℝ}
    (h₁ : O₁.IsDecaying J₁ μ α) (h₂ : O₂.IsDecaying J₂ μ α) :
    (O₁ - O₂).IsDecaying (J₁ + J₂) μ α := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem IsDecaying.smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] [IsBoundedSMul 𝕜 ℂ]
    {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (c : 𝕜) : (c • O).IsDecaying (‖c‖ * J) μ α := by
  intro r h1 hL x
  rw [smul_term, ← smul_one_smul ℂ c (O.term r h1 hL x)]
  have hc : ‖c • (1 : ℂ)‖ ≤ ‖c‖ := by
    have h0 : c • (0 : ℂ) = 0 := by rw [← smul_one_mul c (0 : ℂ), mul_zero]
    simpa [h0] using dist_smul_pair c (0 : ℂ) (1 : ℂ)
  calc ‖(c • (1 : ℂ)) • O.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r)
      = ‖c • (1 : ℂ)‖ * (‖O.term r h1 hL x‖ * (r : ℝ) ^ α * Real.exp (μ * r)) := by
        rw [norm_smul]; ac_rfl
    _ ≤ ‖c‖ * J := mul_le_mul hc (hO r h1 hL x) (by positivity) (norm_nonneg c)

theorem IsDecaying.sum {ι : Type*} (s : Finset ι) (f : ι → LocalDecomposition ℂ D L S)
    (J : ι → ℝ) (μ α : ℝ) (hf : ∀ i ∈ s, (f i).IsDecaying (J i) μ α) :
    (∑ i ∈ s, f i).IsDecaying (∑ i ∈ s, J i) μ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsDecaying.star {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) : (star O).IsDecaying J μ α :=
  fun r h1 hL x => by
    simpa [star_term, ← star_eq_conjTranspose, norm_star] using hO r h1 hL x

private theorem IsDecaying.inv_two_smul_of_add {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying (J + J) μ α) : ((2⁻¹ : ℂ) • O).IsDecaying J μ α := by
  have hJ : ‖(2⁻¹ : ℂ)‖ * (J + J) = J := by
    rw [norm_inv, Complex.norm_ofNat]
    ring
  simpa only [hJ] using hO.smul (2⁻¹ : ℂ)

theorem IsDecaying.hermitianPart {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) : O.hermitianPart.IsDecaying J μ α := by
  rw [hermitianPart_eq]
  exact (hO.add hO.star).inv_two_smul_of_add

theorem IsDecaying.skewHermitianPart {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) : O.skewHermitianPart.IsDecaying J μ α := by
  rw [skewHermitianPart_eq]
  exact (hO.sub hO.star).inv_two_smul_of_add

theorem IsDecaying.filter {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (p : ℕ → (Fin D → ZMod L) → Prop) [∀ r x, Decidable (p r x)] :
    (O.filter p).IsDecaying J μ α := by
  intro r h1 hL x
  rw [filter_term]
  split_ifs
  · exact hO r h1 hL x
  · simpa using hO.nonneg

theorem IsDecaying.restrict {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (B : Finset (Fin D → ZMod L)) :
    (O.restrict B).IsDecaying J μ α := by
  rw [restrict_def]
  exact hO.filter _

theorem IsDecaying.truncate {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (m : ℕ) : (O.truncate m).IsDecaying J μ α := by
  rw [truncate_def]
  exact hO.filter _

theorem IsDecaying.tail {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (m : ℕ) : (O.tail m).IsDecaying J μ α := by
  rw [tail_def]
  exact hO.filter _

/-- **One-site collar padding estimate** (BHM Lemma 4.3): padding a `(J, μ, α)`-decaying
decomposition into one-site collars yields a `(3 ^ max α 0 * exp (2 * μ) * J, μ, α)`-decaying
decomposition. -/
theorem IsDecaying.padOneCollar {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) :
    O.padOneCollar.IsDecaying ((3 : ℝ) ^ max α 0 * Real.exp (2 * μ) * J) μ α := by
  intro r h1 hL z
  by_cases h3 : 3 ≤ r
  · rw [padOneCollar_term_of_le O h3 hL z]
    set q : ℕ := r - 2
    have hq1 : 1 ≤ q := by omega
    have hqL : q ≤ L := by omega
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq1
    have hr_eq : (r : ℝ) = (q : ℝ) + 2 := by exact_mod_cast (show r = q + 2 by omega)
    have hrpow : (r : ℝ) ^ α ≤ (3 : ℝ) ^ max α 0 * (q : ℝ) ^ α :=
      (Real.rpow_le_max_mul_rpow (a := 1) (b := 3) one_pos hqpos.le (by linarith)
        (by linarith) α).trans (mul_le_mul_of_nonneg_right (max_le
          (by rw [Real.one_rpow]; exact Real.one_le_rpow (by norm_num) (le_max_right _ _))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _))) (by positivity))
    have hexp : Real.exp (μ * r) = Real.exp (2 * μ) * Real.exp (μ * q) := by
      rw [hr_eq, ← Real.exp_add]; congr 1; ring
    calc ‖inclusion (periodicCube_sub_two_add_one_subset z) (O.term q hq1 hqL (z + 1))‖ *
            (r : ℝ) ^ α * Real.exp (μ * r)
        ≤ ‖O.term q hq1 hqL (z + 1)‖ * ((3 : ℝ) ^ max α 0 * (q : ℝ) ^ α) *
            (Real.exp (2 * μ) * Real.exp (μ * q)) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le _ _) hrpow
              (by positivity) (norm_nonneg _)) (by positivity)
      _ = (3 : ℝ) ^ max α 0 * Real.exp (2 * μ) *
            (‖O.term q hq1 hqL (z + 1)‖ * (q : ℝ) ^ α * Real.exp (μ * q)) := by ac_rfl
      _ ≤ (3 : ℝ) ^ max α 0 * Real.exp (2 * μ) * J :=
          mul_le_mul_of_nonneg_left (hO q hq1 hqL (z + 1)) (by positivity)
  · rw [padOneCollar_term_of_lt O h1 hL (by omega) z]
    simpa using mul_nonneg (by positivity) hO.nonneg

/-- **Exponential-to-polynomial decay trade-off**: trading any positive exponential rate loss
`t > 0` against a nonnegative polynomial degree increment `a ≥ 0` upgrades a `(J, μ, β)`-decaying
decomposition to `(J * (a / (e * t)) ^ a, μ - t, β + a)`-decaying. -/
theorem IsDecaying.sub_rate_add_degree {O : LocalDecomposition ℂ D L S} {J μ β a t : ℝ}
    (hO : O.IsDecaying J μ β) (ha : 0 ≤ a) (ht : 0 < t) :
    O.IsDecaying (J * (a / (Real.exp 1 * t)) ^ a) (μ - t) (β + a) := by
  intro r h1 hL x
  have hr : 0 < (r : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  have hmax : (r : ℝ) ^ a * Real.exp (-(t * r)) ≤ (a / (Real.exp 1 * t)) ^ a :=
    TauCeti.rpow_mul_exp_neg_mul_le ht ha hr.le
  calc ‖O.term r h1 hL x‖ * (r : ℝ) ^ (β + a) * Real.exp ((μ - t) * r)
      = (‖O.term r h1 hL x‖ * (r : ℝ) ^ β * Real.exp (μ * r)) *
          ((r : ℝ) ^ a * Real.exp (-(t * r))) := by
        rw [Real.rpow_add hr, sub_mul, sub_eq_add_neg, Real.exp_add]
        ac_rfl
    _ ≤ J * (a / (Real.exp 1 * t)) ^ a :=
        mul_le_mul (hO r h1 hL x) hmax (by positivity) hO.nonneg

/-- **Degree-increment trade-off** (BHM Lemma 4.2): for any real parameter `ε` and `a > 0`, a
`(J, μ, β)`-decaying decomposition is also
`((a / e) ^ a * J ^ (1 - ε), μ - J ^ (ε / a), β + a)`-decaying. -/
theorem IsDecaying.degree_add {O : LocalDecomposition ℂ D L S} {J μ β a ε : ℝ}
    (hO : O.IsDecaying J μ β) (ha : 0 < a) :
    O.IsDecaying ((a / Real.exp 1) ^ a * J ^ (1 - ε)) (μ - J ^ (ε / a)) (β + a) := by
  rcases hO.nonneg.eq_or_lt with rfl | hJ
  · rw [isDecaying_const_zero_iff_eq_zero.1 hO]
    exact isDecaying_zero (by positivity)
  · set t : ℝ := J ^ (ε / a)
    have ht : 0 < t := Real.rpow_pos_of_pos hJ _
    have hta : t ^ a = J ^ ε := by
      rw [← Real.rpow_mul hJ.le, div_mul_cancel₀ ε ha.ne']
    have hconst : J * (a / (Real.exp 1 * t)) ^ a = (a / Real.exp 1) ^ a * J ^ (1 - ε) := by
      rw [← div_div a (Real.exp 1) t, Real.div_rpow (by positivity) ht.le, hta,
        Real.rpow_sub hJ, Real.rpow_one, mul_div_left_comm]
    simpa only [hconst] using hO.sub_rate_add_degree ha.le ht

/-- **Scale-wise region operator-norm bound**: if every term at scale `r` has operator norm at
most `M r`, then on any region `B`, `‖O.toLocalMatrix B‖ ≤ B.card * ∑_{1 ≤ r ≤ L} M r`. -/
theorem norm_toLocalMatrix_le_sum_of_norm_le {O : LocalDecomposition ℂ D L S}
    (B : Finset (Fin D → ZMod L)) (M : ℕ → ℝ)
    (hM : ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) x, ‖O.term r h1 hL x‖ ≤ M r) :
    ‖O.toLocalMatrix B‖ ≤ (B.card : ℝ) * ∑ r ∈ Finset.Icc 1 L, M r := by
  rw [toLocalMatrix_def]
  refine (norm_sum_le_of_le (n := fun r => (B.card : ℝ) * M r.val) _ fun r _ => ?_).trans_eq ?_
  · have h1 : 1 ≤ r.val := (Finset.mem_Icc.1 r.property).1
    have hL : r.val ≤ L := (Finset.mem_Icc.1 r.property).2
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun x : Fin D → ZMod L =>
        if x ∈ B then M r.val else 0) fun x _ => ?_).trans_eq (by simp [Finset.sum_ite_mem])
    split_ifs with hB hx
    · exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hM _ h1 hL x)
    · exact (hx (hB (corner_mem_periodicCube h1 x))).elim
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hM _ h1 hL x)
    · simp
  · rw [Finset.sum_attach (Finset.Icc 1 L) fun r => (B.card : ℝ) * M r, Finset.mul_sum]

/-- **Region-wise finite-sum cutoff tail bound**: on any region `B`, truncating a
`(J, μ, α)`-decaying decomposition at side parameter `m` leaves a remainder bounded by
`J * B.card * ∑_{m < r ≤ L} r ^ (-α) * exp (-μ r)`. -/
theorem IsDecaying.norm_toLocalMatrix_tail_le_sum {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (B : Finset (Fin D → ZMod L)) (m : ℕ) :
    ‖(O.tail m).toLocalMatrix B‖ ≤
      J * (B.card : ℝ) * ∑ r ∈ Finset.Ioc m L, (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) := by
  have h := norm_toLocalMatrix_le_sum_of_norm_le (O := O.tail m) B
    (fun r => if m < r then J * (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) else 0)
    fun r h1 hL x => by
      rw [tail_term]
      split_ifs
      · exact hO.norm_term_le r h1 hL x
      · simp
  have hIcc : Finset.Icc 1 L = Finset.Ioc 0 L := by
    rw [← zero_add 1, Finset.Icc_add_one_left_eq_Ioc]
  refine h.trans_eq ?_
  rw [← Finset.sum_filter, hIcc, Finset.Ioc_filter_lt_of_left_le (Nat.zero_le m),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ac_rfl

/-- **Region-wise exponential cutoff tail bound**: if `0 ≤ μ` and `c_tail * L ≤ m`, truncating a
`(J, μ, α)`-decaying decomposition at `m` on a region `B` leaves a remainder of norm at most
`J * B.card * L ^ (1 + max 0 (-α)) * exp (-μ * c_tail * L)`. -/
theorem IsDecaying.norm_toLocalMatrix_tail_le {O : LocalDecomposition ℂ D L S}
    {J μ α c_tail : ℝ} (hO : O.IsDecaying J μ α) (B : Finset (Fin D → ZMod L))
    {m : ℕ} (hμ : 0 ≤ μ) (hc : c_tail * L ≤ m) :
    ‖(O.tail m).toLocalMatrix B‖ ≤
      J * (B.card : ℝ) * (L : ℝ) ^ (1 + max 0 (-α)) * Real.exp (-(μ * (c_tail * L))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hterm (r : ℕ) (hr : r ∈ Finset.Ioc m L) :
      (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) ≤
        (L : ℝ) ^ max 0 (-α) * Real.exp (-(μ * (c_tail * L))) := by
    have ⟨hmr, hrL⟩ := Finset.mem_Ioc.1 hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hrL' : (r : ℝ) ≤ L := by exact_mod_cast hrL
    have hrpow : (r : ℝ) ^ (-α) ≤ (L : ℝ) ^ max 0 (-α) :=
      (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_right 0 (-α))).trans
        (Real.rpow_le_rpow (by positivity) hrL' (le_max_left 0 (-α)))
    have hexp : Real.exp (-(μ * r)) ≤ Real.exp (-(μ * (c_tail * L))) := by
      apply Real.exp_le_exp.2
      have hcm : c_tail * L ≤ (r : ℝ) := hc.trans (by exact_mod_cast hmr.le)
      exact neg_le_neg (mul_le_mul_of_nonneg_left hcm hμ)
    exact mul_le_mul hrpow hexp (by positivity) (by positivity)
  have hcard : ((Finset.Ioc m L).card : ℝ) ≤ L := by
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le L m
  calc ‖(O.tail m).toLocalMatrix B‖
      ≤ J * (B.card : ℝ) * ∑ r ∈ Finset.Ioc m L, (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) :=
        hO.norm_toLocalMatrix_tail_le_sum B m
    _ ≤ J * (B.card : ℝ) * ∑ _r ∈ Finset.Ioc m L,
          (L : ℝ) ^ max 0 (-α) * Real.exp (-(μ * (c_tail * L))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (mul_nonneg hO.nonneg (by positivity))
    _ = J * (B.card : ℝ) * ((Finset.Ioc m L).card : ℝ) *
          ((L : ℝ) ^ max 0 (-α) * Real.exp (-(μ * (c_tail * L)))) := by
        simp [mul_assoc]
    _ ≤ J * (B.card : ℝ) * (L : ℝ) *
          ((L : ℝ) ^ max 0 (-α) * Real.exp (-(μ * (c_tail * L)))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard (mul_nonneg hO.nonneg (by positivity))) (by positivity)
    _ = J * (B.card : ℝ) * (L : ℝ) ^ (1 + max 0 (-α)) * Real.exp (-(μ * (c_tail * L))) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        ac_rfl

/-- **Region-wise operator-norm bound** for a `(J, μ, α)`-decaying decomposition. -/
theorem IsDecaying.norm_toLocalMatrix_le_sum {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (B : Finset (Fin D → ZMod L)) :
    ‖O.toLocalMatrix B‖ ≤
      J * (B.card : ℝ) * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) := by
  simpa [← Finset.Icc_add_one_left_eq_Ioc] using hO.norm_toLocalMatrix_tail_le_sum B 0

/-- **Finite-sum cutoff tail bound**: truncating a `(J, μ, α)`-decaying decomposition at side
parameter `m` leaves a remainder bounded by `J * L ^ D * ∑_{m < r ≤ L} r ^ (-α) * exp (-μ r)`. -/
theorem IsDecaying.norm_toMatrix_tail_le_sum {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) (m : ℕ) :
    ‖(O.tail m).toMatrix‖ ≤
      J * (L : ℝ) ^ D * ∑ r ∈ Finset.Ioc m L, (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) := by
  simpa [ZMod.card] using hO.norm_toLocalMatrix_tail_le_sum Finset.univ m

/-- **Exponential cutoff tail bound**: if `0 ≤ μ` and `c_tail * L ≤ m`, truncating a
`(J, μ, α)`-decaying decomposition at `m` leaves a remainder of norm at most
`J * L ^ (D + 1 + max 0 (-α)) * exp (-μ * c_tail * L)`. -/
theorem IsDecaying.norm_toMatrix_tail_le {O : LocalDecomposition ℂ D L S} {J μ α c_tail : ℝ}
    (hO : O.IsDecaying J μ α) {m : ℕ} (hμ : 0 ≤ μ) (hc : c_tail * L ≤ m) :
    ‖(O.tail m).toMatrix‖ ≤
      J * (L : ℝ) ^ ((D : ℝ) + 1 + max 0 (-α)) * Real.exp (-(μ * (c_tail * L))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h : ‖(O.tail m).toMatrix‖ ≤
      J * (L : ℝ) ^ D * (L : ℝ) ^ (1 + max 0 (-α)) * Real.exp (-(μ * (c_tail * L))) := by
    simpa [ZMod.card] using hO.norm_toLocalMatrix_tail_le Finset.univ hμ hc
  have hpow : (L : ℝ) ^ D * (L : ℝ) ^ (1 + max 0 (-α)) =
      (L : ℝ) ^ ((D : ℝ) + 1 + max 0 (-α)) := by
    rw [← Real.rpow_natCast (L : ℝ) D, ← Real.rpow_add hLpos, add_assoc]
  refine h.trans_eq ?_
  rw [← hpow]
  ring

/-- **Global operator-norm bound** for a `(J, μ, α)`-decaying decomposition. -/
theorem IsDecaying.norm_toMatrix_le_sum {O : LocalDecomposition ℂ D L S} {J μ α : ℝ}
    (hO : O.IsDecaying J μ α) :
    ‖O.toMatrix‖ ≤
      J * (L : ℝ) ^ D * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ (-α) * Real.exp (-(μ * r)) := by
  simpa [ZMod.card] using hO.norm_toLocalMatrix_le_sum Finset.univ

/-! ### Per-site weighted sum bounds for `toInteraction` -/

/-- Triangle-inequality bound on a single support term `‖O.toInteraction hO Z‖ * w Z`. -/
private theorem norm_toInteraction_mul_le {O : LocalDecomposition ℂ D L S} (hO : O.IsHermitian)
    (w : Finset (Fin D → ZMod L) → ℝ) (M W : ℕ → ℝ)
    (hw : ∀ Z, 0 ≤ w Z)
    (hM : ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) x, ‖O.term r h1 hL x‖ ≤ M r)
    (hW : ∀ r, 1 ≤ r → r ≤ L → ∀ x, w (periodicCube D L r x) ≤ W r)
    (Z : Finset (Fin D → ZMod L)) :
    ‖O.toInteraction hO Z‖ * w Z ≤
      ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
        if periodicCube D L r.val x = Z then M r.val * W r.val else 0 := by
  rw [toInteraction_apply]
  refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun r _ => norm_sum_le _ _)) (hw Z)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : periodicCube D L r.val x = Z
  · subst h
    rw [dite_eq_left rfl, ite_eq_left rfl]
    exact mul_le_mul
      (hM r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 x)
      (hW r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 x)
      (hw _) ((norm_nonneg _).trans
        (hM r.val (Finset.mem_Icc.1 r.property).1 (Finset.mem_Icc.1 r.property).2 x))
  · simp [h]

/-- Per-site sum over `Z ∋ u` of the `r`-cube multiplicities at a single scale `r`. -/
private theorem sum_filter_cube_eq_le (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L)
    (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·), ∑ x : Fin D → ZMod L,
        (if periodicCube D L r x = Z then c else 0) ≤
      (r : ℝ) ^ D * c := by
  have hsub : B.powerset.filter (u ∈ ·) ⊆ Finset.univ.filter (u ∈ ·) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  calc ∑ Z ∈ B.powerset.filter (u ∈ ·), ∑ x : Fin D → ZMod L,
          (if periodicCube D L r x = Z then c else 0)
      = ∑ Z ∈ B.powerset.filter (u ∈ ·),
          ∑ _x ∈ Finset.univ.filter fun x : Fin D → ZMod L =>
            periodicCube D L r x = Z, c := by
          simp_rw [Finset.sum_filter]
    _ ≤ ∑ Z ∈ Finset.univ.filter (u ∈ ·),
          ∑ _x ∈ Finset.univ.filter fun x : Fin D → ZMod L =>
            periodicCube D L r x = Z, c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => hc
    _ = ∑ _x ∈ Finset.univ.filter fun x : Fin D → ZMod L =>
          u ∈ periodicCube D L r x, c := by
        rw [Finset.sum_fiberwise_eq_sum_filter (s := Finset.univ)
          (t := Finset.univ.filter (u ∈ ·)) (g := periodicCube D L r) (f := fun _ => c)]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ ≤ (r : ℝ) ^ D * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.filter fun x : Fin D → ZMod L =>
            u ∈ periodicCube D L r x).card : ℝ) ≤ (r : ℝ) ^ D := by
          exact_mod_cast card_corners_mem_periodicCube_le u
        exact mul_le_mul_of_nonneg_right hcard hc

/-- Master per-site weighted sum bound for `O.toInteraction hO` from scale-wise norm bounds `M r`
and weight bounds `W r`. -/
theorem sum_norm_toInteraction_mul_le_of_norm_le {O : LocalDecomposition ℂ D L S}
    (hO : O.IsHermitian) (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L)
    (w : Finset (Fin D → ZMod L) → ℝ) (M W : ℕ → ℝ)
    (hw : ∀ Z, 0 ≤ w Z)
    (hM : ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) x, ‖O.term r h1 hL x‖ ≤ M r)
    (hW : ∀ r, 1 ≤ r → r ≤ L → ∀ x, w (periodicCube D L r x) ≤ W r) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·), ‖O.toInteraction hO Z‖ * w Z ≤
      ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ D * (M r * W r) := by
  calc ∑ Z ∈ B.powerset.filter (u ∈ ·), ‖O.toInteraction hO Z‖ * w Z
      ≤ ∑ Z ∈ B.powerset.filter (u ∈ ·), ∑ r ∈ (Finset.Icc 1 L).attach, ∑ x : Fin D → ZMod L,
          if periodicCube D L r.val x = Z then M r.val * W r.val else 0 :=
        Finset.sum_le_sum fun Z _ => norm_toInteraction_mul_le hO w M W hw hM hW Z
    _ = ∑ r ∈ (Finset.Icc 1 L).attach, ∑ Z ∈ B.powerset.filter (u ∈ ·), ∑ x : Fin D → ZMod L,
          if periodicCube D L r.val x = Z then M r.val * W r.val else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ (Finset.Icc 1 L).attach, (r.val : ℝ) ^ D * (M r.val * W r.val) :=
        Finset.sum_le_sum fun r _ => by
          have hr1 : 1 ≤ r.val := (Finset.mem_Icc.1 r.property).1
          have hrL : r.val ≤ L := (Finset.mem_Icc.1 r.property).2
          exact sum_filter_cube_eq_le B u r.val
            (mul_nonneg ((norm_nonneg _).trans (hM r.val hr1 hrL 0))
              ((hw _).trans (hW r.val hr1 hrL 0)))
    _ = ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ D * (M r * W r) :=
        Finset.sum_attach (Finset.Icc 1 L) fun r => (r : ℝ) ^ D * (M r * W r)

/-- General per-site weighted sum bound for the interaction associated to a `(J, μ, α)`-decaying
decomposition: if `w` is nonnegative and bounded by `W r` on every `r`-cube, then at every site
`u` and region `B`, `∑_{u ∈ Z ⊆ B} ‖O.toInteraction hO Z‖ * w Z` is bounded by
`J * ∑_{1 ≤ r ≤ L} r ^ (D - α) * exp (-μ r) * W r`. -/
theorem sum_norm_toInteraction_mul_le {O : LocalDecomposition ℂ D L S} (hO : O.IsHermitian)
    {J μ α : ℝ} (hdec : O.IsDecaying J μ α) (B : Finset (Fin D → ZMod L))
    (u : Fin D → ZMod L) (w : Finset (Fin D → ZMod L) → ℝ) (W : ℕ → ℝ)
    (hw : ∀ Z, 0 ≤ w Z)
    (hW : ∀ r, 1 ≤ r → r ≤ L → ∀ x, w (periodicCube D L r x) ≤ W r) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·), ‖O.toInteraction hO Z‖ * w Z ≤
      J * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ ((D : ℝ) - α) * Real.exp (-(μ * r)) * W r := by
  have h := sum_norm_toInteraction_mul_le_of_norm_le hO B u w
    (fun r => J * (r : ℝ) ^ (-α) * Real.exp (-(μ * r))) W hw hdec.norm_term_le hW
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hr).1
  rw [sub_eq_add_neg, Real.rpow_add hrpos, Real.rpow_natCast]
  ac_rfl

/-- On a periodic `r`-cube, if `δ (periodicCube D L r x) ≤ b r` and `ν ≥ 0`, then
`|A| * exp (ν * δ A) ≤ r ^ D * exp (ν * b r)`. -/
private theorem card_mul_exp_periodicCube_le {ν : ℝ} (hν : 0 ≤ ν)
    (δ : Finset (Fin D → ZMod L) → ℝ) (b : ℕ → ℝ)
    (hδ : ∀ r, 1 ≤ r → r ≤ L → ∀ x, δ (periodicCube D L r x) ≤ b r)
    {r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ L) (x : Fin D → ZMod L) :
    ((periodicCube D L r x).card : ℝ) * Real.exp (ν * δ (periodicCube D L r x)) ≤
      (r : ℝ) ^ D * Real.exp (ν * b r) := by
  have hcard : ((periodicCube D L r x).card : ℝ) ≤ (r : ℝ) ^ D := by
    exact_mod_cast card_periodicCube_le x
  exact mul_le_mul hcard (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hδ r hr1 hrL x) hν))
    (by positivity) (by positivity)

/-- Per-site weighted sum bound for any diameter-like function `δ` bounded by `b r` on every
periodic `r`-cube (`1 ≤ r ≤ L`) and any `ν ≥ 0`: with weight `|Z| * exp (ν * δ Z)`, at every site
`u` and region `B`, `∑_{u ∈ Z ⊆ B} ‖O.toInteraction hO Z‖ * (|Z| * exp (ν * δ Z))` is bounded by
`J * ∑_{1 ≤ r ≤ L} r ^ (2D - α) * exp (ν * b r - μ * r)`. -/
theorem sum_norm_toInteraction_mul_card_mul_exp_le {O : LocalDecomposition ℂ D L S}
    (hO : O.IsHermitian) {J μ ν α : ℝ} (hdec : O.IsDecaying J μ α) (hν : 0 ≤ ν)
    (δ : Finset (Fin D → ZMod L) → ℝ) (b : ℕ → ℝ)
    (hδ : ∀ r, 1 ≤ r → r ≤ L → ∀ x, δ (periodicCube D L r x) ≤ b r)
    (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·),
        ‖O.toInteraction hO Z‖ * ((Z.card : ℝ) * Real.exp (ν * δ Z)) ≤
      J * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ (2 * (D : ℝ) - α) * Real.exp (ν * b r - μ * r) := by
  have h := sum_norm_toInteraction_mul_le hO hdec B u
    (fun Z => (Z.card : ℝ) * Real.exp (ν * δ Z))
    (fun r => (r : ℝ) ^ D * Real.exp (ν * b r))
    (fun _ => by positivity)
    fun r hr1 hrL x => card_mul_exp_periodicCube_le hν δ b hδ hr1 hrL x
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hr).1
  calc (r : ℝ) ^ ((D : ℝ) - α) * Real.exp (-(μ * r)) * ((r : ℝ) ^ D * Real.exp (ν * b r))
      = ((r : ℝ) ^ ((D : ℝ) - α) * (r : ℝ) ^ (D : ℝ)) *
          (Real.exp (ν * b r) * Real.exp (-(μ * r))) := by
        rw [Real.rpow_natCast]; ac_rfl
    _ = (r : ℝ) ^ (2 * (D : ℝ) - α) * Real.exp (ν * b r - μ * r) := by
        rw [← Real.rpow_add hrpos, ← Real.exp_add, ← sub_eq_add_neg,
          show (D : ℝ) - α + D = 2 * D - α by ring]

/-- **Per-site `ℓ∞`-weighted sum bound**: for a `(J, μ, α)`-decaying Hermitian decomposition and
`0 ≤ ν`, at every site `u` and region `B`,
`∑_{u ∈ Z ⊆ B} ‖O.toInteraction hO Z‖ * (|Z| * exp (ν * Z.periodicDiamInf))` is at most
`J * ∑_{1 ≤ r ≤ L} r ^ (2D - α) * exp (ν * (r - 1) - μ * r)`. -/
theorem sum_norm_toInteraction_mul_card_mul_exp_periodicDiamInf_le
    {O : LocalDecomposition ℂ D L S} (hO : O.IsHermitian) {J μ ν α : ℝ}
    (hdec : O.IsDecaying J μ α) (hν : 0 ≤ ν)
    (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·),
        ‖O.toInteraction hO Z‖ * ((Z.card : ℝ) * Real.exp (ν * Z.periodicDiamInf)) ≤
      J * ∑ r ∈ Finset.Icc 1 L,
        (r : ℝ) ^ (2 * (D : ℝ) - α) * Real.exp (ν * ((r - 1 : ℕ) : ℝ) - μ * r) :=
  sum_norm_toInteraction_mul_card_mul_exp_le hO hdec hν (fun Z => (Z.periodicDiamInf : ℝ))
    (fun r => ((r - 1 : ℕ) : ℝ))
    (fun _ _ _ x => by exact_mod_cast periodicDiamInf_periodicCube_le x) B u

/-- **Matched-rate per-site `ℓ∞`-weighted sum bound**: for a `(J, μ, α)`-decaying Hermitian
decomposition with `0 ≤ μ`, at every site `u` and region `B`,
`∑_{u ∈ Z ⊆ B} ‖O.toInteraction hO Z‖ * (|Z| * exp (μ * Z.periodicDiamInf))` is at most
`J * ∑_{1 ≤ r ≤ L} r ^ (2D - α)`. Uniformity in `L` requires this finite sum to be bounded (for
example, `α > 2 * D + 1`). -/
theorem sum_norm_toInteraction_mul_card_mul_exp_periodicDiamInf_le_sum_rpow
    {O : LocalDecomposition ℂ D L S} (hO : O.IsHermitian) {J μ α : ℝ}
    (hdec : O.IsDecaying J μ α) (hμ : 0 ≤ μ)
    (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·),
        ‖O.toInteraction hO Z‖ * ((Z.card : ℝ) * Real.exp (μ * Z.periodicDiamInf)) ≤
      J * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) ^ (2 * (D : ℝ) - α) := by
  refine (sum_norm_toInteraction_mul_card_mul_exp_periodicDiamInf_le hO hdec hμ B u).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) hdec.nonneg
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hsub : μ * ((r - 1 : ℕ) : ℝ) - μ * r ≤ 0 := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
    linarith
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 hsub) (by positivity)

/-- **Per-site `ℓ¹`-weighted sum bound**: for a `(J, μ, α)`-decaying Hermitian decomposition and
`0 ≤ ν`, at every site `u` and region `B`,
`∑_{u ∈ Z ⊆ B} ‖O.toInteraction hO Z‖ * (|Z| * exp (ν * Z.periodicDiamOne))` is at most
`J * ∑_{1 ≤ r ≤ L} r ^ (2D - α) * exp (ν * D * (r - 1) - μ * r)`. -/
theorem sum_norm_toInteraction_mul_card_mul_exp_periodicDiamOne_le
    {O : LocalDecomposition ℂ D L S} (hO : O.IsHermitian) {J μ ν α : ℝ}
    (hdec : O.IsDecaying J μ α) (hν : 0 ≤ ν)
    (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·),
        ‖O.toInteraction hO Z‖ * ((Z.card : ℝ) * Real.exp (ν * Z.periodicDiamOne)) ≤
      J * ∑ r ∈ Finset.Icc 1 L,
        (r : ℝ) ^ (2 * (D : ℝ) - α) * Real.exp (ν * (D * ((r - 1 : ℕ) : ℝ)) - μ * r) :=
  sum_norm_toInteraction_mul_card_mul_exp_le hO hdec hν (fun Z => (Z.periodicDiamOne : ℝ))
    (fun r => (D : ℝ) * ((r - 1 : ℕ) : ℝ))
    (fun _ _ _ x => by exact_mod_cast periodicDiamOne_periodicCube_le x) B u

/-- **Per-site `ℓ¹`-weighted sum bound for single-scale terms**: if `O` is supported solely on
`r = q` cubes with operator norms at most `g ≥ 0`, then for `ν ≥ 0`, at every site `u` and region
`B`, `∑_{u ∈ Z ⊆ B} ‖O.toInteraction hO Z‖ * (|Z| * exp (ν * Z.periodicDiamOne))` is at most the
`L`-independent bound `q ^ (2 * D) * g * exp (ν * D * (q - 1))`. Setting `q = 2` yields the
elementary `2`-cube bound `4 ^ D * g * exp (ν * D)`. -/
theorem sum_norm_toInteraction_mul_card_mul_exp_periodicDiamOne_le_of_term_eq_zero
    {O : LocalDecomposition ℂ D L S} (hO : O.IsHermitian) (q : ℕ) {g ν : ℝ}
    (hg : 0 ≤ g) (hν : 0 ≤ ν)
    (hsupp : ∀ r (h1 : 1 ≤ r) (hL : r ≤ L) x, r ≠ q → O.term r h1 hL x = 0)
    (hnorm : ∀ (h1 : 1 ≤ q) (hL : q ≤ L) x, ‖O.term q h1 hL x‖ ≤ g)
    (B : Finset (Fin D → ZMod L)) (u : Fin D → ZMod L) :
    ∑ Z ∈ B.powerset.filter (u ∈ ·),
        ‖O.toInteraction hO Z‖ * ((Z.card : ℝ) * Real.exp (ν * Z.periodicDiamOne)) ≤
      (q : ℝ) ^ (2 * D) * g * Real.exp (ν * (D * ((q - 1 : ℕ) : ℝ))) := by
  have h := sum_norm_toInteraction_mul_le_of_norm_le hO B u
    (fun Z => (Z.card : ℝ) * Real.exp (ν * Z.periodicDiamOne))
    (fun r => if r = q then g else 0)
    (fun r => (r : ℝ) ^ D * Real.exp (ν * (D * ((r - 1 : ℕ) : ℝ))))
    (fun _ => by positivity)
    (fun r h1 hL x => by
      by_cases hr : r = q
      · subst hr; simp only [ite_true]; exact hnorm h1 hL x
      · simp only [hr, ite_false, hsupp r h1 hL x hr, norm_zero, le_refl])
    fun r hr1 hrL x => card_mul_exp_periodicCube_le hν (fun Z => (Z.periodicDiamOne : ℝ))
      (fun r => (D : ℝ) * ((r - 1 : ℕ) : ℝ))
      (fun _ _ _ x => by exact_mod_cast periodicDiamOne_periodicCube_le x) hr1 hrL x
  have hterm (r : ℕ) :
      (r : ℝ) ^ D * ((if r = q then g else 0) *
          ((r : ℝ) ^ D * Real.exp (ν * (D * ((r - 1 : ℕ) : ℝ))))) =
        if r = q then (q : ℝ) ^ (2 * D) * g * Real.exp (ν * (D * ((q - 1 : ℕ) : ℝ))) else 0 := by
    by_cases hr : r = q
    · subst hr
      simp only [ite_true]
      rw [show (2 * D) = D + D by omega, pow_add]
      ac_rfl
    · simp [hr]
  refine h.trans ?_
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · positivity

end Decay

/-! ### Non-vacuity witnesses -/

section Witnesses

variable {S : Type*} {D L : ℕ} [NeZero L] [Fintype S] [DecidableEq S]

/-- For nonempty `S` and any real `μ`, `α`, there is a termwise Hermitian `(exp μ, μ, α)`-decaying
local decomposition whose full-volume operator `toMatrix` is nonzero. -/
theorem exists_isHermitian_isDecaying_toMatrix_ne_zero [Nonempty S] (μ α : ℝ) :
    ∃ O : LocalDecomposition ℂ D L S,
      O.IsHermitian ∧ O.IsDecaying (Real.exp μ) μ α ∧ O.toMatrix ≠ 0 := by
  have h1L : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  refine ⟨single 1 0 1, isHermitian_single Matrix.isHermitian_one, ?_, ?_⟩
  · refine (isDecaying_single 1 0 1 μ α).mono ?_ le_rfl le_rfl
    simp
  · rw [toMatrix_single 1 le_rfl h1L 0 1, map_one]
    exact one_ne_zero

/-- For nonempty `S` and any real `μ`, `α`, there is a termwise skew-Hermitian
`(exp μ, μ, α)`-decaying local decomposition whose full-volume operator `toMatrix` is nonzero. -/
theorem exists_isSkewHermitian_isDecaying_toMatrix_ne_zero [Nonempty S] (μ α : ℝ) :
    ∃ O : LocalDecomposition ℂ D L S,
      O.IsSkewHermitian ∧ O.IsDecaying (Real.exp μ) μ α ∧ O.toMatrix ≠ 0 := by
  -- Scale the Hermitian witness by `I`.
  obtain ⟨O, hH, hdec, hne⟩ :=
    exists_isHermitian_isDecaying_toMatrix_ne_zero (D := D) (L := L) (S := S) μ α
  refine ⟨I • O, ?_, ?_, ?_⟩
  · exact isSkewHermitian_iff_mem_skewAdjoint.2 <|
      Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.2 (isHermitian_iff_isSelfAdjoint.1 hH)
  · simpa [Complex.norm_I] using hdec.smul I
  · rw [toMatrix_smul]
    exact smul_ne_zero Complex.I_ne_zero hne

end Witnesses

end LocalDecomposition

end TauCeti.QuantumSpin
