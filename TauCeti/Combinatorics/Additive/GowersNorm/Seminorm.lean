/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.CauchySchwarz
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Box norms are seminorms, and they control the cut norm

Let `X 0, …, X (k - 1)` carry probability measures `μ i` and write `P = Measure.pi μ`. This file
derives from the Gowers–Cauchy–Schwarz inequality `TauCeti.MeasureTheory.norm_boxInner_le` the
properties that make the box norm `boxNorm μ` a seminorm on `L^(2 ^ k)(P)` in positive dimension,
together with its control of integrals against products of functions of fewer variables:

* `TauCeti.MeasureTheory.boxNorm_conj`, `TauCeti.MeasureTheory.boxNorm_smul`,
  `TauCeti.MeasureTheory.boxNorm_const`: the box norm is invariant under conjugation, absolutely
  homogeneous, and the box norm of a constant `c` is `‖c‖`;
* `TauCeti.MeasureTheory.boxInner_add`: the **multilinear expansion** of the box inner product of
  a sum of two families into the `2 ^ (2 ^ k)` box inner products of their mixtures;
* `TauCeti.MeasureTheory.boxNorm_add_le`: the **triangle inequality**, obtained by bounding each
  term of the multilinear expansion by the Gowers–Cauchy–Schwarz inequality;
* `TauCeti.MeasureTheory.boxNorm_le_eLpNorm`, `TauCeti.MeasureTheory.boxNorm_le_of_norm_le`: the
  box norm is at most the `L^(2 ^ k)` norm, hence at most any bound on `‖F‖`;
* `TauCeti.MeasureTheory.norm_integral_mul_prod_le_boxNorm`: **control of the cut norm**. If each
  `u j` is `1`-bounded and does not depend on the coordinate `j`, then
  `‖∫ F * ∏ j, u j dP‖ ≤ boxNorm μ F`. This is the Gowers–Cauchy–Schwarz inequality for the
  family carrying `F` at the vertex `0`, `conj (u j)` at the vertex with a single `1` in
  position `j`, and `1` elsewhere.

In dimension two, with `X 0` and `X 1` the vertex sets of a bipartite graph, the cut-norm bound
says that the box norm of `F` controls `∫ F (x, y) * a x * b y` for all `1`-bounded `a` and `b`,
the cut norm of `F`.

## References

* W. T. Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*, Ann. of Math.
  166 (2007) 897–946.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B, (B.7).
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

section Conj

/-- Conjugating every member of a family conjugates its box inner product. -/
theorem boxInner_conj (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ (fun ω x ↦ conj (F ω x)) = conj (boxInner μ F) := by
  simp only [boxInner_def, ← integral_conj, map_prod, conjPow_conj]

/-- The box norm is invariant under complex conjugation. -/
@[simp]
theorem boxNorm_conj (F : (∀ i, X i) → ℂ) : boxNorm μ (fun x ↦ conj (F x)) = boxNorm μ F := by
  rw [boxNorm_def, boxNorm_def, boxInner_conj μ fun _ ↦ F, Complex.conj_re]

end Conj

section Smul

/-- In positive dimension, scaling every member of a family by `c` scales its box inner product
by `‖c‖ ^ 2 ^ k`. -/
theorem boxInner_smul (hk : k ≠ 0) (c : ℂ) (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ (fun ω ↦ c • F ω) = ((‖c‖ ^ 2 ^ k : ℝ) : ℂ) * boxInner μ F := by
  simp only [boxInner_def, Pi.smul_apply, smul_eq_mul, map_mul, prod_mul_distrib,
    prod_conjPow_eq_norm_pow hk, integral_const_mul]

variable [∀ i, SigmaFinite (μ i)]

/-- In positive dimension, the box norm is absolutely homogeneous. -/
theorem boxNorm_smul (hk : k ≠ 0) (c : ℂ) (F : (∀ i, X i) → ℂ) :
    boxNorm μ (c • F) = ‖c‖ * boxNorm μ F := by
  rw [← pow_left_inj₀ (boxNorm_nonneg μ hk _)
    (mul_nonneg (norm_nonneg c) (boxNorm_nonneg μ hk F)) (pow_ne_zero k two_ne_zero), mul_pow,
    boxNorm_pow_eq_re_boxInner, boxNorm_pow_eq_re_boxInner, boxInner_smul μ hk c fun _ ↦ F,
    Complex.re_ofReal_mul]

end Smul

section Probability

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- In positive dimension, the box norm of the constant function `c` on a product of probability
spaces is `‖c‖`. -/
@[simp]
theorem boxNorm_const (hk : k ≠ 0) (c : ℂ) :
    boxNorm μ (fun _ ↦ c) = ‖c‖ := by
  rw [← pow_left_inj₀ (boxNorm_nonneg μ hk _) (norm_nonneg c) (pow_ne_zero k two_ne_zero),
    boxNorm_pow_eq_re_boxInner]
  simp only [boxInner_def, prod_conjPow_eq_norm_pow hk, integral_const, probReal_univ, one_smul,
    Complex.ofReal_re]

/-- The box norm is at most the `L^(2 ^ k)` norm. -/
theorem boxNorm_le_eLpNorm {F : (∀ i, X i) → ℂ} (hF : MemLp F (2 ^ k) (Measure.pi μ)) :
    boxNorm μ F ≤ (eLpNorm F (2 ^ k) (Measure.pi μ)).toReal := by
  have h : boxNorm μ F ^ 2 ^ k ≤ (eLpNorm F (2 ^ k) (Measure.pi μ)).toReal ^ 2 ^ k := by
    rw [boxNorm_pow_eq_re_boxInner, boxInner_def]
    calc _ ≤ ‖∫ x : (∀ i, X i) × (∀ i, X i), ∏ ω, conjPow ω (F (select ω x.1 x.2))
          ∂((Measure.pi μ).prod (Measure.pi μ))‖ := Complex.re_le_norm _
      _ ≤ _ := norm_integral_le_integral_norm _
      _ ≤ _ := (integral_norm_prod_conjPow_select_le (Fintype.card_fin k) fun _ ↦ hF).trans_eq
          (by simp)
  exact le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) ENNReal.toReal_nonneg h

/-- The box norm of an almost everywhere bounded function is at most the bound. -/
theorem boxNorm_le_of_norm_le {F : (∀ i, X i) → ℂ} (hF : AEStronglyMeasurable F (Measure.pi μ))
    {C : ℝ} (hC : ∀ᵐ x ∂Measure.pi μ, ‖F x‖ ≤ C) : boxNorm μ F ≤ C := by
  obtain ⟨x, hx⟩ := hC.exists
  refine (boxNorm_le_eLpNorm μ (MemLp.of_bound hF C hC)).trans
    (ENNReal.toReal_le_of_le_ofReal ((norm_nonneg _).trans hx) ?_)
  simpa using eLpNorm_le_of_ae_bound (p := 2 ^ k) hF hC

/-- **The multilinear expansion of the box inner product.** For families `F` and `G` in
`L^(2 ^ k)`, the box inner product of the family `F + G` is the sum, over the ways `S` of choosing
at each vertex `ω` between `F ω` and `G ω`, of the box inner products of the resulting families. -/
theorem boxInner_add {F G : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ))
    (hG : ∀ ω, MemLp (G ω) (2 ^ k) (Measure.pi μ)) :
    boxInner μ (fun ω ↦ F ω + G ω) =
      ∑ S : (Fin k → Bool) → Bool, boxInner μ fun ω ↦ if S ω then G ω else F ω := by
  have hFG (S : (Fin k → Bool) → Bool) (ω : Fin k → Bool) :
      MemLp (if S ω then G ω else F ω) (2 ^ k) (Measure.pi μ) := by
    split_ifs
    exacts [hG ω, hF ω]
  simp only [boxInner_def]
  rw [← integral_finsetSum _ fun S _ ↦ integrable_prod_conjPow_select (Fintype.card_fin k)
    (hFG S)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  calc ∏ ω, conjPow ω ((F ω + G ω) (select ω x.1 x.2))
      = ∏ ω, ∑ b : Bool, conjPow ω ((if b then G ω else F ω) (select ω x.1 x.2)) := by
        simp [add_comm]
    _ = _ := Fintype.prod_sum _

/-- **The triangle inequality for box norms**, for functions in `L^(2 ^ k)`. -/
theorem boxNorm_add_le {F G : (∀ i, X i) → ℂ} (hF : MemLp F (2 ^ k) (Measure.pi μ))
    (hG : MemLp G (2 ^ k) (Measure.pi μ)) :
    boxNorm μ (F + G) ≤ boxNorm μ F + boxNorm μ G := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- In dimension zero the box norm is the real part of the box inner product, which is
    -- additive.
    have hre (H : (∀ i : Fin 0, X i) → ℂ) : boxNorm μ H = (boxInner μ fun _ ↦ H).re := by
      simpa using boxNorm_pow_eq_re_boxInner μ H
    have hupd (H : (∀ i : Fin 0, X i) → ℂ) :
        (fun _ : Fin 0 → Bool ↦ H) = Function.update (fun _ ↦ F) 0 H :=
      funext fun ω ↦ by rw [Subsingleton.elim ω 0, Function.update_self]
    have h := boxInner_update_add μ (F := fun _ ↦ F) (0 : Fin 0 → Bool)
      (fun ω hω ↦ absurd (Subsingleton.elim ω 0) hω) hF hG
    simp only [← hupd] at h
    rw [hre, hre, hre, h, Complex.add_re]
  have hsum : ‖boxInner μ fun _ ↦ F + G‖ ≤ (boxNorm μ F + boxNorm μ G) ^ 2 ^ k := by
    rw [boxInner_add μ (F := fun _ ↦ F) (G := fun _ ↦ G) (fun _ ↦ hF) (fun _ ↦ hG)]
    calc _ ≤ ∑ S : (Fin k → Bool) → Bool, ‖boxInner μ fun ω ↦ if S ω then G else F‖ :=
          norm_sum_le _ _
      _ ≤ ∑ S : (Fin k → Bool) → Bool, ∏ ω, if S ω then boxNorm μ G else boxNorm μ F := by
          refine sum_le_sum fun S _ ↦ ?_
          have hS (ω : Fin k → Bool) : MemLp (if S ω then G else F) (2 ^ k) (Measure.pi μ) := by
            split_ifs
            exacts [hG, hF]
          refine (norm_boxInner_le μ hk (fun ω ↦ if S ω then G else F) hS).trans_eq ?_
          exact prod_congr rfl fun ω _ ↦ apply_ite (boxNorm μ) _ _ _
      _ = ∏ _ω : Fin k → Bool, ∑ b : Bool, if b then boxNorm μ G else boxNorm μ F :=
          (Fintype.prod_sum fun (_ : Fin k → Bool) (b : Bool) ↦
            if b then boxNorm μ G else boxNorm μ F).symm
      _ = _ := by simp [add_comm]
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
    (add_nonneg (boxNorm_nonneg μ hk F) (boxNorm_nonneg μ hk G)) ?_
  rw [boxNorm_pow_eq_re_boxInner]
  exact (Complex.re_le_norm _).trans hsum

omit [∀ i, MeasurableSpace (X i)] in
/-- The product over the vertices `ω` of a box of the family carrying `F` at `0`,
`conj (u j)` at `Pi.single j true` and `1` elsewhere is `F x⁰ * ∏ j, u j x⁰`, when `u j` does not
depend on the coordinate `j`. -/
private theorem prod_conjPow_cutNormFamily_select (F : (∀ i, X i) → ℂ)
    (u : Fin k → (∀ i, X i) → ℂ) (hdep : ∀ j x y, (∀ i, i ≠ j → x i = y i) → u j x = u j y)
    (x₀ x₁ : ∀ i, X i) :
    ∏ ω, conjPow ω ((if ω = 0 then F (select ω x₀ x₁) else 1) *
        ∏ j, if ω = Pi.single j true then conj (u j (select ω x₀ x₁)) else 1) =
      F x₀ * ∏ j, u j x₀ := by
  have hodd (j : Fin k) : Odd (hammingNorm (Pi.single j true : Fin k → Bool)) := by
    rw [(hammingNorm_eq_one_iff_exists_eq_single (x := (Pi.single j true : Fin k → Bool))).2
      ⟨j, true, by simp, rfl⟩]
    exact odd_one
  have hsel (j : Fin k) : u j (select (Pi.single j true) x₀ x₁) = u j x₀ :=
    hdep j _ _ fun i hi ↦ by simp [select_apply, hi]
  simp only [map_mul, map_prod, prod_mul_distrib, apply_ite (conjPow _), map_one]
  rw [prod_comm]
  simp [prod_ite_eq', conjPow_apply_of_odd (hodd _), hsel]

/-- **Control of the cut norm by the box norm.** In positive dimension, for `F` in `L^(2 ^ k)`
and `1`-bounded functions `u j` such that `u j x` does not depend on the coordinate `x j`,
`‖∫ F * ∏ j, u j‖ ≤ boxNorm μ F`. -/
theorem norm_integral_mul_prod_le_boxNorm (hk : k ≠ 0) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) {u : Fin k → (∀ i, X i) → ℂ}
    (hu : ∀ j, AEStronglyMeasurable (u j) (Measure.pi μ)) (hu1 : ∀ j x, ‖u j x‖ ≤ 1)
    (hdep : ∀ j x y, (∀ i, i ≠ j → x i = y i) → u j x = u j y) :
    ‖∫ x, F x * ∏ j, u j x ∂Measure.pi μ‖ ≤ boxNorm μ F := by
  -- The family carrying `F` at the vertex `0`, `conj (u j)` at the vertex `Pi.single j true`,
  -- and `1` at the other vertices.
  set G : (Fin k → Bool) → (∀ i, X i) → ℂ := fun ω x ↦
    (if ω = 0 then F x else 1) * ∏ j, if ω = Pi.single j true then conj (u j x) else 1 with hG
  have hsingle (j : Fin k) : (0 : Fin k → Bool) ≠ Pi.single j true := fun h ↦ by
    simpa [Bool.zero_eq_false] using congr_fun h j
  have hG0 : G 0 = F := funext fun x ↦ by simp [hG, hsingle]
  have hGω {ω : Fin k → Bool} (hω : ω ≠ 0) :
      G ω = fun x ↦ ∏ j, if ω = Pi.single j true then conj (u j x) else 1 :=
    funext fun x ↦ by simp [hG, hω]
  have hGmeas {ω : Fin k → Bool} (hω : ω ≠ 0) : AEStronglyMeasurable (G ω) (Measure.pi μ) := by
    rw [hGω hω]
    refine Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦ ?_
    split_ifs
    exacts [(hu j).star, aestronglyMeasurable_const]
  have hGbound {ω : Fin k → Bool} (hω : ω ≠ 0) (x : ∀ i, X i) : ‖G ω x‖ ≤ 1 := by
    rw [hGω hω, norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      split_ifs
      exacts [(Complex.norm_conj _).trans_le (hu1 j x), norm_one.le]
  have hGLp (ω : Fin k → Bool) : MemLp (G ω) (2 ^ k) (Measure.pi μ) := by
    rcases eq_or_ne ω 0 with rfl | hω
    · rwa [hG0]
    · exact MemLp.of_bound (hGmeas hω) 1 (ae_of_all _ (hGbound hω))
  -- Its box inner product is the integral of `F * ∏ j, u j`.
  have hbox : boxInner μ G = ∫ x, F x * ∏ j, u j x ∂Measure.pi μ := by
    rw [boxInner_def]
    simp only [hG, prod_conjPow_cutNormFamily_select F u hdep]
    simp [integral_fun_fst (fun x ↦ F x * ∏ j, u j x)]
  calc _ = ‖boxInner μ G‖ := by rw [hbox]
    _ ≤ ∏ ω, boxNorm μ (G ω) := norm_boxInner_le μ hk G hGLp
    _ = boxNorm μ (G 0) * ∏ ω ∈ univ.erase 0, boxNorm μ (G ω) :=
        (mul_prod_erase _ _ (mem_univ 0)).symm
    _ ≤ boxNorm μ (G 0) * 1 := mul_le_mul_of_nonneg_left
        (prod_le_one₀ (fun _ _ ↦ boxNorm_nonneg μ hk _) fun _ hω ↦ boxNorm_le_of_norm_le μ
          (hGmeas (ne_of_mem_erase hω)) (ae_of_all _ (hGbound (ne_of_mem_erase hω))))
        (boxNorm_nonneg μ hk _)
    _ = boxNorm μ F := by rw [mul_one, hG0]

end Probability

end TauCeti.MeasureTheory
