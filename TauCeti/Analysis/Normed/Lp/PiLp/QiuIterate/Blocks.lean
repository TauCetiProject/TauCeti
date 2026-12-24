/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.QiuIterate.Basic

/-!
# Isometric blocks in iterated mixed norms

The iterates of `X ↦ ℓ^p_2(ℓ^q_2(X))` contain arbitrarily large finite ℓ^p and ℓ^q sums of
the original fibre isometrically. Fixing every inner coordinate gives the ℓ^p blocks;
fixing every outer coordinate gives the ℓ^q blocks. At depth `n` each block contains
`2 ^ n` copies of the fibre.

These blocks supply the obstructions to improving the uniform type and cotype exponents
of the iterates or of their infinite direct sum.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.10.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.3.17.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti.QiuIterate

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

-- Split the first bit from the remaining word in the block recursion.
private def consSplit (r : ℝ≥0∞) [Fact (1 ≤ r)] (n : ℕ) :
    (PiLp r fun _ : Fin (n + 1) → Fin 2 ↦ E) ≃ₗᵢ[𝕜]
      PiLp r (fun _ : Fin 2 ↦ PiLp r fun _ : Fin n → Fin 2 ↦ E) :=
  let e := (Equiv.sigmaEquivProd (Fin 2) (Fin n → Fin 2)).trans
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2))
  (LinearIsometryEquiv.piLpCongrLeft r 𝕜 E e).symm.trans
    (LinearIsometryEquiv.piLpCurry 𝕜 r (fun _ : Fin 2 ↦ fun _ : Fin n → Fin 2 ↦ E))

private theorem consSplit_apply (r : ℝ≥0∞) [Fact (1 ≤ r)] (n : ℕ)
    (x : PiLp r fun _ : Fin (n + 1) → Fin 2 ↦ E) (i : Fin 2) :
    consSplit 𝕜 E r n x i = WithLp.toLp r (fun w ↦ x (Fin.cons i w)) := by
  simp [consSplit, LinearIsometryEquiv.piLpCongrLeft_apply, funext_iff,
    Sigma.curry, Equiv.piCongrLeft'_apply, Fin.consEquiv_apply, Equiv.sigmaEquivProd_apply]

/-- The ℓ^p block indexed by binary words of length `n`, obtained by fixing every
inner coordinate at zero. -/
def outerEmbedding : (n : ℕ) →
    (PiLp p fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[𝕜] QiuIterate p q E n
  | 0 =>
    { toLinearMap := PiLp.projₗ p (fun _ : Fin 0 → Fin 2 ↦ E) default
      norm_map' x := (PiLp.norm_apply_eq_norm
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' x default) }
  | n + 1 =>
    (LinearIsometry.piLpMap p fun _ : Fin 2 ↦
      (PiLp.singleLI q (fun _ : Fin 2 ↦ QiuIterate p q E n) 0).comp
        (outerEmbedding n)).comp (consSplit 𝕜 E p n).toLinearIsometry

/-- The ℓ^q block indexed by binary words of length `n`, obtained by fixing every
outer coordinate at zero. -/
def innerEmbedding : (n : ℕ) →
    (PiLp q fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[𝕜] QiuIterate p q E n
  | 0 =>
    { toLinearMap := PiLp.projₗ q (fun _ : Fin 0 → Fin 2 ↦ E) default
      norm_map' x := (PiLp.norm_apply_eq_norm
        (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' x default) }
  | n + 1 =>
    (PiLp.singleLI p (fun _ : Fin 2 ↦ PiLp q (fun _ : Fin 2 ↦ QiuIterate p q E n)) 0).comp
      ((LinearIsometry.piLpMap q fun _ : Fin 2 ↦ innerEmbedding n).comp
        (consSplit 𝕜 E q n).toLinearIsometry)

/-- The depth-zero ℓ^p block reads its sole coordinate. -/
-- The simpNF linter rejects this form as an inapplicable simp rule.
theorem outerEmbedding_zero_apply (x : PiLp p fun _ : Fin 0 → Fin 2 ↦ E) :
    outerEmbedding (p := p) (q := q) 𝕜 E 0 x = x default := (rfl)

/-- The depth-zero ℓ^q block reads its sole coordinate. -/
-- The simpNF linter rejects this form as an inapplicable simp rule.
theorem innerEmbedding_zero_apply (x : PiLp q fun _ : Fin 0 → Fin 2 ↦ E) :
    innerEmbedding (p := p) (q := q) 𝕜 E 0 x = x default := (rfl)

/-- The ℓ^p embedding reads the outer bit and vanishes off the zero inner slot. -/
@[simp] theorem outerEmbedding_succ_apply (n : ℕ)
    (x : PiLp p fun _ : Fin (n + 1) → Fin 2 ↦ E) (i j : Fin 2) :
    outerEmbedding (p := p) (q := q) 𝕜 E (n + 1) x i j =
      if j = 0 then outerEmbedding (p := p) (q := q) 𝕜 E n
        (WithLp.toLp p fun w ↦ x (Fin.cons i w)) else 0 := by
  by_cases hj : j = 0 <;>
    simp [outerEmbedding, hj, consSplit_apply]

/-- The ℓ^q embedding reads the inner bit and vanishes off the zero outer slot. -/
@[simp] theorem innerEmbedding_succ_apply (n : ℕ)
    (x : PiLp q fun _ : Fin (n + 1) → Fin 2 ↦ E) (i j : Fin 2) :
    innerEmbedding (p := p) (q := q) 𝕜 E (n + 1) x i j =
      if i = 0 then innerEmbedding (p := p) (q := q) 𝕜 E n
        (WithLp.toLp q fun w ↦ x (Fin.cons j w)) else 0 := by
  by_cases hi : i = 0 <;>
    simp [innerEmbedding, hi, consSplit_apply]

/-- An ℓ^p sum of at most `2 ^ n` copies of the fibre embeds isometrically in the
mixed-norm iterate of depth `n`. -/
theorem nonempty_linearIsometry_piLp_outer (ι : Type*) [Fintype ι] (n : ℕ)
    (hι : Fintype.card ι ≤ 2 ^ n) :
    Nonempty ((PiLp p fun _ : ι ↦ E) →ₗᵢ[𝕜] QiuIterate p q E n) := by
  obtain ⟨e⟩ : Nonempty (ι ↪ (Fin n → Fin 2)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fun, Fintype.card_fin] using hι
  exact ⟨(outerEmbedding (p := p) (q := q) 𝕜 E n).comp
    (LinearIsometry.piLpExtendByZero p 𝕜 E e)⟩

/-- An ℓ^q sum of at most `2 ^ n` copies of the fibre embeds isometrically in the
mixed-norm iterate of depth `n`. -/
theorem nonempty_linearIsometry_piLp_inner (ι : Type*) [Fintype ι] (n : ℕ)
    (hι : Fintype.card ι ≤ 2 ^ n) :
    Nonempty ((PiLp q fun _ : ι ↦ E) →ₗᵢ[𝕜] QiuIterate p q E n) := by
  obtain ⟨e⟩ : Nonempty (ι ↪ (Fin n → Fin 2)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fun, Fintype.card_fin] using hι
  exact ⟨(innerEmbedding (p := p) (q := q) 𝕜 E n).comp
    (LinearIsometry.piLpExtendByZero q 𝕜 E e)⟩

end TauCeti.QiuIterate
