/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.QiuIterate.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Coordinates
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.DirectSum
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Lp.ProdLp.FinTwo
import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Norm
import TauCeti.Analysis.Normed.Module.SteinConstant.Tensor
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Process.Filtration.TruncTop

/-!
# Stein constants of the coordinates of iterated mixed norms

The coordinate basis `TauCeti.QiuIterate.basis` of an iterate of the scalar field under
`X ↦ ℓ^p_2(ℓ^q_2(X))` is 1-unconditional. Hence its Stein constant is at most the optimal upper
randomized UMD constant of the iterate, at every finite exponent `r ≥ 1`.

On the first iterate `ℓ^p_2(ℓ^q_2)`, the Stein constant of the coordinates is at least the norm
`c(p, q)` of Qiu's two-point projection `TauCeti.qiuProjection`. The test lives on the uniform
two-point space. The two averaged coordinates come first and are conditioned on the trivial
σ-algebra, the two unchanged ones come last and are not conditioned. At the second sample point
the two rows are interchanged, which does not change any mixed norm. Consequently `c(p, q)` is at
most the upper randomized UMD constant of `ℓ^p_2(ℓ^q_2)`. Since `c(p, q) > 1` when `p ≠ q`,
that constant then exceeds one.

The coordinates of depth `n + 1` form the tensor family of the first-block coordinates and the
coordinates of depth `n`, so their Stein constant is at least the product of those two Stein
constants (`TauCeti.steinConstant_mul_steinConstant_le`). Hence the Stein constant of the
coordinates of depth `n + 1` is at least `c(p, q) ^ (n + 1)`, and the upper randomized UMD
constant of the iterate of depth `n` is at least `c(p, q) ^ n`. Off the diagonal these grow
geometrically, so the ℓʳ sum of all iterates, reflexive for `1 < r < ∞`, has
infinite upper randomized UMD constant: it is a reflexive space without UMD.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 313–318.
-/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal

namespace TauCeti.QiuIterate

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (p q) in
/-- **Stein constants of the coordinates of iterates.** The Stein constant of the coordinate
basis of an iterate of the scalar field is at most the optimal upper randomized UMD constant of
the iterate, at every finite exponent `r ≥ 1`. -/
theorem steinConstant_basis_le_betaRandom {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [CompleteSpace 𝕜] (n : ℕ) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ∞) :
    steinConstant 𝕜 (basis (p := p) (q := q) 𝕜 n) ≤
      UMD.betaRandom (QiuIterate p q 𝕜 n) true r :=
  UMD.steinConstant_le_betaRandom (norm_sum_units_smul_smul_basis n) hr hr_top

section FirstBlock

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The two-point space carrying the first-block Stein test. -/
private abbrev twoPoint : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ

/-- The filtration of the first-block test: trivial at times `0` and `1`, discrete afterwards. -/
private abbrev twoPointFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
  (⊥ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2))).truncTop 2

/-- The order in which the first-block test visits the four coordinates: the first column,
then the second, each from the top row down. -/
private def firstBlockOrder : Fin 4 ≃ Index 1 where
  toFun := ![⟨0, 0, PUnit.unit⟩, ⟨1, 0, PUnit.unit⟩, ⟨0, 1, PUnit.unit⟩, ⟨1, 1, PUnit.unit⟩]
  invFun k := ⟨2 * k.2.1.val + k.1.val, by omega⟩
  left_inv j := by fin_cases j <;> rfl
  right_inv := by
    rintro ⟨i, j, ⟨⟩⟩
    fin_cases i <;> fin_cases j <;> rfl

/-- The first-block test conditions exactly the first-column coordinates trivially. -/
private theorem twoPointFiltration_firstBlockOrder (j : Fin 4) :
    twoPointFiltration j.val =
      if (firstBlockOrder j).2.1 = 0 then ⊥ else (inferInstance : MeasurableSpace (Fin 2)) := by
  -- The bottom filtration is by definition the constant filtration at `⊥`.
  have hbot (i : ℕ) : (⊥ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2))) i = ⊥ :=
    Filtration.const_apply i
  fin_cases j <;> simp [firstBlockOrder, hbot]

/-- The norm of a first-block vector, as a binary mixed norm of its two rows. -/
private theorem norm_leafEquiv_one (y : Index 1 → 𝕜) :
    ‖leafEquiv (p := p) (q := q) 𝕜 𝕜 1 y‖ =
      ‖toLp p (toLp q (y ⟨0, 0, PUnit.unit⟩, y ⟨0, 1, PUnit.unit⟩),
        toLp q (y ⟨1, 0, PUnit.unit⟩, y ⟨1, 1, PUnit.unit⟩))‖ := by
  have hrow (i : Fin 2) : ‖leafEquiv (p := p) (q := q) 𝕜 𝕜 1 y i‖ =
      ‖toLp q (y ⟨i, 0, PUnit.unit⟩, y ⟨i, 1, PUnit.unit⟩)‖ := by
    have hleaf (j : Fin 2) : leafEquiv (p := p) (q := q) 𝕜 𝕜 1 y i j = y ⟨i, j, PUnit.unit⟩ :=
      (leafEquiv_succ_apply 𝕜 𝕜 0 y i j).trans (leafEquiv_zero_apply _ _ _)
    simp [PiLp.norm_finTwo, hleaf]
  rw [PiLp.norm_finTwo]
  refine le_antisymm ?_ ?_ <;>
    simpa only [one_mul] using WithLp.prod_mul_norm_le_mul_norm (p := p) (c := 1) (d := 1)
      (by simp [hrow]) (by simp [hrow])

/-- Conditioning the first-block test coefficients built from a matrix `w`, whose rows are
interchanged at the second sample point: the first column is averaged, the second is kept. -/
private theorem condExp_twoPoint (w : Fin 2 → Fin 2 → 𝕜) (j : Fin 4) :
    twoPoint[fun ω ↦ w ((firstBlockOrder j).1 + ω) (firstBlockOrder j).2.1 |
        twoPointFiltration j.val] =
      fun ω ↦ if (firstBlockOrder j).2.1 = 0 then (w 0 0 + w 1 0) / 2
        else w ((firstBlockOrder j).1 + ω) (firstBlockOrder j).2.1 := by
  rw [twoPointFiltration_firstBlockOrder]
  split_ifs with h
  · rw [condExp_bot]
    funext ω
    simp only [h, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin,
      Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨(firstBlockOrder j).1, rfl⟩ with h' | h' <;>
      simp [h', div_eq_inv_mul, add_comm, mul_add, Algebra.smul_def, map_ofNat]
  · exact condExp_of_stronglyMeasurable le_rfl .of_discrete .of_finite

/-- The Stein test on the first block: with the rows of `u` interchanged at the second sample
point, conditioning reproduces Qiu's projection of `u` at both sample points. -/
private theorem ofReal_norm_qiuProjection_apply_le {C : ℝ≥0∞}
    (hC : SteinBound 𝕜 (basis (p := p) (q := q) 𝕜 1) C)
    (u : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    ENNReal.ofReal ‖qiuProjection p q 𝕜 u‖ ≤ C * ENNReal.ofReal ‖u‖ := by
  let e := firstBlockOrder
  let v : Fin 2 → Fin 2 → 𝕜 := ![![u.fst.fst, u.fst.snd], ![u.snd.fst, u.snd.snd]]
  -- Leaf values of the input and of the conditioned output at the sample point `ω`.
  let y (ω : Fin 2) (k : Index 1) : 𝕜 := v (k.1 + ω) k.2.1
  let z (ω : Fin 2) (k : Index 1) : 𝕜 :=
    if k.2.1 = 0 then (v 0 0 + v 1 0) / 2 else v (k.1 + ω) k.2.1
  have hsum (w : Fin 2 → Index 1 → 𝕜) (ω : Fin 2) :
      ∑ j, w ω (e j) • basis (p := p) (q := q) 𝕜 1 (e j) = leafEquiv 𝕜 𝕜 1 (w ω) := by
    rw [e.sum_comp (fun k ↦ w ω k • basis (p := p) (q := q) 𝕜 1 k), sum_smul_basis]
  -- Interchanging the two rows does not change a binary mixed norm.
  have hswap (a b : WithLp q (𝕜 × 𝕜)) : ‖toLp p (b, a)‖ = ‖toLp p (a, b)‖ :=
    (LinearIsometryEquiv.withLpProdComm p 𝕜 _ _).norm_map (toLp p (a, b))
  have hu : toLp p (toLp q (u.fst.fst, u.fst.snd), toLp q (u.snd.fst, u.snd.snd)) = u := by
    simp only [WithLp.fst, WithLp.snd, Prod.mk.eta, toLp_ofLp]
  have hin (ω : Fin 2) : ‖leafEquiv (p := p) (q := q) 𝕜 𝕜 1 (y ω)‖ = ‖u‖ := by
    rw [norm_leafEquiv_one]
    fin_cases ω
    · simpa [y, v] using congrArg norm hu
    · simpa [y, v, hu] using hswap (toLp q (u.fst.fst, u.fst.snd)) (toLp q (u.snd.fst, u.snd.snd))
  have hout (ω : Fin 2) :
      ‖leafEquiv (p := p) (q := q) 𝕜 𝕜 1 (z ω)‖ = ‖qiuProjection p q 𝕜 u‖ := by
    rw [norm_leafEquiv_one, qiuProjection_apply]
    fin_cases ω
    · simp [z, v]
    · simpa [z, v, add_comm] using hswap _ _
  have hlhs : eLpNorm (fun ω ↦ ∑ j, twoPoint[fun ω ↦ y ω (e j) | twoPointFiltration j.val] ω •
      basis (p := p) (q := q) 𝕜 1 (e j)) 1 twoPoint = ENNReal.ofReal ‖qiuProjection p q 𝕜 u‖ := by
    rw [eLpNorm_eq_ofReal_of_ae_norm_eq (c := ‖qiuProjection p q 𝕜 u‖) .of_discrete
      (.of_forall fun ω ↦ ?_) one_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
      ENNReal.one_rpow, mul_one]
    simp only [y, e, condExp_twoPoint]
    rw [← hout ω, ← hsum z ω]
  have hrhs : eLpNorm (fun ω ↦ ∑ j, y ω (e j) • basis (p := p) (q := q) 𝕜 1 (e j)) ∞ twoPoint =
      ENNReal.ofReal ‖u‖ := by
    rw [eLpNorm_eq_ofReal_of_ae_norm_eq (c := ‖u‖) .of_discrete
      (.of_forall fun ω ↦ by rw [hsum y ω, hin]) ENNReal.top_ne_zero
      (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one]
  rw [← hlhs, ← hrhs]
  exact (steinBound_iff.mp hC) (Fin 2) twoPoint twoPointFiltration 4 e.toEmbedding
    (fun j ω ↦ y ω (e j)) (fun _ ↦ .of_discrete)

/-- **Qiu's lower bound on the first block.** The Stein constant of the coordinates of
`ℓ^p_2(ℓ^q_2)` is at least the norm of Qiu's two-point projection. -/
theorem ofReal_norm_qiuProjection_le_steinConstant_basis :
    ENNReal.ofReal ‖qiuProjection p q 𝕜‖ ≤ steinConstant 𝕜 (basis (p := p) (q := q) 𝕜 1) := by
  refine le_steinConstant_iff.mpr fun C hC ↦ ?_
  rcases eq_or_ne C ∞ with rfl | hC_top
  · exact le_top
  rw [← ENNReal.ofReal_toReal hC_top]
  refine ENNReal.ofReal_le_ofReal
    (ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun u ↦ ?_)
  have h := ofReal_norm_qiuProjection_apply_le hC u
  rwa [← ENNReal.ofReal_toReal hC_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

variable (p q) in
/-- The norm of Qiu's two-point projection is at most the optimal upper randomized UMD constant
of `ℓ^p_2(ℓ^q_2)`, at every finite exponent `r ≥ 1`. -/
theorem ofReal_norm_qiuProjection_le_betaRandom {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ∞) :
    ENNReal.ofReal ‖qiuProjection p q 𝕜‖ ≤ UMD.betaRandom (QiuIterate p q 𝕜 1) true r :=
  ofReal_norm_qiuProjection_le_steinConstant_basis.trans
    (steinConstant_basis_le_betaRandom p q 1 hr hr_top)

variable (𝕜) in
/-- Off the diagonal `p ≠ q`, the optimal upper randomized UMD constant of `ℓ^p_2(ℓ^q_2)` is
strictly greater than one, at every finite exponent `r ≥ 1`. -/
theorem one_lt_betaRandom_of_ne (hpq : p ≠ q) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ∞) :
    1 < UMD.betaRandom (QiuIterate p q 𝕜 1) true r :=
  (ENNReal.one_lt_ofReal.mpr (one_lt_norm_qiuProjection hpq)).trans_le
    (ofReal_norm_qiuProjection_le_betaRandom p q hr hr_top)

end FirstBlock

section Tensor

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The leaves of depth `n + 1` are the pairs of a first-block position and a leaf of depth `n`
below it. -/
private def indexSuccEquiv (n : ℕ) : Index 1 × Index n ≃ Index (n + 1) where
  toFun w := ⟨w.1.1, w.1.2.1, w.2⟩
  invFun k := (⟨k.1, k.2.1, PUnit.unit⟩, k.2.2)
  left_inv := by rintro ⟨⟨i, j, ⟨⟩⟩, k⟩; rfl
  right_inv := by rintro ⟨i, j, k⟩; rfl

/-- The coordinates of depth `n + 1` form the tensor family of the first-block coordinates and
the coordinates of depth `n`. -/
private theorem norm_sum_sum_smul_basis_indexSuccEquiv (n : ℕ) (s : Finset (Index 1))
    (u : Finset (Index n)) (c : Index 1 → Index n → 𝕜) :
    ‖∑ a ∈ s, ∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 (n + 1) (indexSuccEquiv n (a, k))‖ =
      ‖∑ a ∈ s, (‖∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 n k‖ : 𝕜) •
        basis (p := p) (q := q) 𝕜 1 a‖ := by
  -- Extend the coefficients by zero outside `s` and `u`.
  set d : Index 1 → Index n → 𝕜 := fun a k ↦ if a ∈ s ∧ k ∈ u then c a k else 0
  have hd (a : Index 1) (ha : a ∈ s) :
      ∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 n k = leafEquiv (p := p) (q := q) 𝕜 𝕜 n (d a) := by
    rw [← sum_smul_basis]
    simp [d, ha, ite_smul, Finset.sum_ite_mem]
  have hd₀ (a : Index 1) (ha : a ∉ s) : d a = 0 := funext fun k ↦ by simp [d, ha]
  have hlhs :
      ∑ a ∈ s, ∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 (n + 1) (indexSuccEquiv n (a, k)) =
      leafEquiv (p := p) (q := q) 𝕜 𝕜 (n + 1)
        fun K ↦ d ((indexSuccEquiv n).symm K).1 ((indexSuccEquiv n).symm K).2 := by
    rw [← sum_smul_basis, ← (indexSuccEquiv n).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ by simp [hd₀ a ha]]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ u) fun k _ hk ↦ by simp [d, hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [d, ha, hk]
  have hrhs : ∑ a ∈ s, (‖∑ k ∈ u, c a k • basis (p := p) (q := q) 𝕜 n k‖ : 𝕜) •
        basis (p := p) (q := q) 𝕜 1 a =
      leafEquiv (p := p) (q := q) 𝕜 𝕜 1
        fun a ↦ (‖leafEquiv (p := p) (q := q) 𝕜 𝕜 n (d a)‖ : 𝕜) := by
    rw [← sum_smul_basis]
    exact (Finset.sum_congr rfl fun a ha ↦ by rw [hd a ha]).trans
      (Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ by simp [hd₀ a ha])
  rw [hlhs, hrhs, norm_leafEquiv_succ]
  refine norm_leafEquiv_congr fun a ↦ ?_
  rcases a with ⟨i, j, ⟨⟩⟩
  simp [indexSuccEquiv]

/-- **Stein constants along Qiu's iterates.** The Stein constant of the coordinates of depth
`n + 1` is at least the product of the Stein constants of the first-block coordinates and of the
coordinates of depth `n`. -/
theorem steinConstant_basis_one_mul_le (n : ℕ) :
    steinConstant 𝕜 (basis (p := p) (q := q) 𝕜 1) * steinConstant 𝕜 (basis (p := p) (q := q) 𝕜 n) ≤
      steinConstant 𝕜 (basis (p := p) (q := q) 𝕜 (n + 1)) := by
  rw [← steinConstant_comp_equiv (indexSuccEquiv n)]
  exact steinConstant_mul_steinConstant_le (norm_sum_ofReal_norm_smul_basis 1)
    (norm_sum_sum_smul_basis_indexSuccEquiv n)

/-- **Geometric growth of Stein constants** (Qiu). The Stein constant of the coordinates of the
iterate of depth `n + 1` is at least the `(n + 1)`th power of the norm `c(p, q)` of Qiu's
two-point projection. -/
theorem ofReal_norm_qiuProjection_pow_le_steinConstant_basis (n : ℕ) :
    ENNReal.ofReal ‖qiuProjection p q 𝕜‖ ^ (n + 1) ≤
      steinConstant 𝕜 (basis (p := p) (q := q) 𝕜 (n + 1)) := by
  induction n with
  | zero =>
    simpa using ofReal_norm_qiuProjection_le_steinConstant_basis (p := p) (q := q) (𝕜 := 𝕜)
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul' ofReal_norm_qiuProjection_le_steinConstant_basis ih).trans
      (steinConstant_basis_one_mul_le (n + 1))

variable (p q) in
/-- **Geometric growth of the upper randomized UMD constants of the iterates** (Qiu). At every
finite exponent `r ≥ 1`, the optimal upper randomized UMD constant of the iterate of depth `n` is
at least `c(p, q) ^ n`. -/
theorem ofReal_norm_qiuProjection_pow_le_betaRandom (n : ℕ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hr_top : r ≠ ∞) :
    ENNReal.ofReal ‖qiuProjection p q 𝕜‖ ^ n ≤ UMD.betaRandom (QiuIterate p q 𝕜 n) true r := by
  rcases n with _ | n
  · have : Nontrivial (QiuIterate p q 𝕜 0) := inferInstanceAs (Nontrivial 𝕜)
    simpa using UMD.one_le_betaRandom (E := QiuIterate p q 𝕜 0) (upper := true)
      (zero_lt_one.trans_le hr).ne'
  · exact (ofReal_norm_qiuProjection_pow_le_steinConstant_basis n).trans
      (steinConstant_basis_le_betaRandom p q (n + 1) hr hr_top)

variable (𝕜) in
/-- **A reflexive space without UMD** (Qiu). Off the diagonal `p ≠ q`, the ℓʳ sum of the
iterates has infinite optimal upper randomized UMD constant at every finite exponent `r ≥ 1`. -/
theorem betaRandom_lp_eq_top_of_ne (hpq : p ≠ q) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ∞) :
    UMD.betaRandom (lp (fun n ↦ QiuIterate p q 𝕜 n) r) true r = ∞ := by
  have hle (n : ℕ) : UMD.betaRandom (QiuIterate p q 𝕜 n) true r ≤
      UMD.betaRandom (lp (fun n ↦ QiuIterate p q 𝕜 n) r) true r :=
    UMD.le_betaRandom_iff.2 fun C hC ↦ ((UMD.randomBound_lp_iff hr_top).1 hC n).betaRandom_le
  refine top_unique (le_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_top_iff.2
    (ENNReal.one_lt_ofReal.mpr (one_lt_norm_qiuProjection (𝕜 := 𝕜) hpq))) fun n ↦ ?_)
  exact (ofReal_norm_qiuProjection_pow_le_betaRandom p q n Fact.out hr_top).trans (hle n)

end Tensor

end TauCeti.QiuIterate
