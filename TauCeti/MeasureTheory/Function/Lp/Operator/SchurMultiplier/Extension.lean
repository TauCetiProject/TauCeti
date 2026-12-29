/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Extension
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm

/-!
# The bounded extension of a Schur multiplier to `S_p`

Let `μ` and `ν` be σ-finite measures, with scalars `𝕜 = ℝ` or `ℂ`, and let `1 ≤ p ≤ ∞`. The Schur
multiplier `S_M` with symbol `M ∈ L^∞(μ ⊗ ν)` is defined on the Hilbert–Schmidt class
`S₂(L²(ν), L²(μ))` by multiplying kernels. When its `S_p` norm `‖S_M‖_p`
(`TauCeti.schurMultiplierNorm`) is finite, `S_M` extends to a bounded operator

`S_M : S_p(L²(ν), L²(μ)) → S_p(L²(ν), L²(μ))`

(`MeasureTheory.Lp.schurMultiplierExtension`), the continuous linear map that agrees with `S_M`
on `S₂ ∩ S_p` (`MeasureTheory.Lp.toContinuousLinearMap_schurMultiplierExtension`). At `p = ∞` it
acts on the compact operators. For `p > 2` the elements of `S_p` need not have a square-integrable
kernel, so multiplying kernels does not define it directly.

* Its operator norm is `‖S_M‖_p` (`MeasureTheory.Lp.enorm_schurMultiplierExtension`).
* It is determined by its values on finite-rank operators
  (`MeasureTheory.Lp.schurMultiplierExtension_unique`).
* For `p ≤ 2` it is the restriction of `S_M` to `S_p ⊆ S₂`
  (`MeasureTheory.Lp.inclusion_schurMultiplierExtension`), and for `2 ≤ p` it extends `S_M` from
  `S₂ ⊆ S_p` (`MeasureTheory.Lp.schurMultiplierExtension_inclusion`). At `p = 2` it is `S_M`
  (`MeasureTheory.Lp.schurMultiplierExtension_two`).
* It is linear and multiplicative in the symbol (`MeasureTheory.Lp.schurMultiplierExtension_add`,
  `MeasureTheory.Lp.schurMultiplierExtension_smul`, `MeasureTheory.Lp.schurMultiplierExtension_one`,
  `MeasureTheory.Lp.schurMultiplierExtension_mul`).
* For an elementary symbol `(x, y) ↦ f x * g y` it is the two-sided multiplication
  `A ↦ D_f A D_g` on all of `S_p`
  (`MeasureTheory.Lp.toContinuousLinearMap_schurMultiplierExtension_prodMul`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for Schur multipliers on `S_p`.
* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) **198** (2023), 1229–1260.
-/

public section

noncomputable section

open TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section

variable (M : Lp 𝕜 ∞ (μ.prod ν)) (hM : schurMultiplierNorm p M ≠ ∞)

/-- **The bounded extension of a Schur multiplier** of finite norm `‖S_M‖_p`: the continuous
linear operator on `S_p(L²(ν), L²(μ))` that agrees with `S_M` on `S₂ ∩ S_p`. -/
def schurMultiplierExtension :
    SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  (schurMultiplierOperator M).toLinearMap.schattenMapExtension
    (by rwa [← schurMultiplierNorm_def])

/-- The extension of a Schur multiplier is the bounded extension of `S_M` as a linear map on
Hilbert–Schmidt operators. -/
theorem schurMultiplierExtension_def :
    schurMultiplierExtension M hM = (schurMultiplierOperator M).toLinearMap.schattenMapExtension
      (by rwa [← schurMultiplierNorm_def]) :=
  (rfl)

/-- **The extension agrees with `S_M` on `S₂ ∩ S_p`**: if `A ∈ S_p` and `B ∈ S₂` are the same
operator, then the extension at `A` is `S_M(B)`. -/
theorem toContinuousLinearMap_schurMultiplierExtension
    {A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (h : A.toContinuousLinearMap = B.toContinuousLinearMap) :
    (schurMultiplierExtension M hM A).toContinuousLinearMap =
      (schurMultiplierOperator M B).toContinuousLinearMap :=
  LinearMap.toContinuousLinearMap_schattenMapExtension _ _ h

/-- The extension agrees with `S_M` on finite-rank operators. -/
@[simp]
theorem toContinuousLinearMap_schurMultiplierExtension_finiteRankToSchatten
    (A : ContinuousLinearMap.finiteRange 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (schurMultiplierExtension M hM (finiteRankToSchatten p A)).toContinuousLinearMap =
      (schurMultiplierOperator M (finiteRankToSchatten 2 A)).toContinuousLinearMap :=
  LinearMap.toContinuousLinearMap_schattenMapExtension_finiteRankToSchatten _ _ A

/-- **The extension has norm `‖S_M‖_p`.** -/
@[simp]
theorem enorm_schurMultiplierExtension :
    ‖schurMultiplierExtension M hM‖ₑ = schurMultiplierNorm p M := by
  rw [schurMultiplierExtension_def, LinearMap.enorm_schattenMapExtension, schurMultiplierNorm_def]

/-- The operator norm of the extension is the finite real number `‖S_M‖_p`. -/
theorem norm_schurMultiplierExtension :
    ‖schurMultiplierExtension M hM‖ = (schurMultiplierNorm p M).toReal := by
  rw [← enorm_schurMultiplierExtension M hM, toReal_eNorm]

variable {M} in
/-- **Uniqueness of the extension.** A continuous linear operator on `S_p(L²(ν), L²(μ))` that
agrees with `S_M` on finite-rank operators is the bounded extension of `S_M`. -/
theorem schurMultiplierExtension_unique
    {R : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (hR : ∀ A : ContinuousLinearMap.finiteRange 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ),
      (R (finiteRankToSchatten p A)).toContinuousLinearMap =
        (schurMultiplierOperator M (finiteRankToSchatten 2 A)).toContinuousLinearMap) :
    schurMultiplierExtension M hM = R :=
  LinearMap.schattenMapExtension_unique _ hR

/-- For `p ≤ 2` the extension is the restriction of `S_M` to `S_p ⊆ S₂`. -/
@[simp]
theorem inclusion_schurMultiplierExtension (hp : p ≤ 2)
    (A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    SchattenClass.inclusion hp (schurMultiplierExtension M hM A) =
      schurMultiplierOperator M (SchattenClass.inclusion hp A) :=
  LinearMap.inclusion_schattenMapExtension _ _ hp A

/-- For `2 ≤ p` the extension agrees with `S_M` on all of `S₂ ⊆ S_p`. -/
@[simp]
theorem schurMultiplierExtension_inclusion (hp : 2 ≤ p)
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    schurMultiplierExtension M hM (SchattenClass.inclusion hp B) =
      SchattenClass.inclusion hp (schurMultiplierOperator M B) :=
  LinearMap.schattenMapExtension_inclusion _ _ hp B

/-- **The Hilbert–Schmidt endpoint.** At `p = 2` the extension is `S_M` itself. -/
@[simp]
theorem schurMultiplierExtension_two :
    schurMultiplierExtension (p := 2) M (by simp) = schurMultiplierOperator M :=
  ContinuousLinearMap.ext <| LinearMap.schattenMapExtension_two_apply _ _

/-- The extension is homogeneous in the symbol. -/
theorem schurMultiplierExtension_smul (c : 𝕜) :
    schurMultiplierExtension (c • M) (schurMultiplierNorm_smul_ne_top c hM) =
      c • schurMultiplierExtension M hM := by
  simpa only [schurMultiplierExtension_def, schurMultiplierOperator_smul,
    ContinuousLinearMap.toLinearMap_smul] using
    LinearMap.schattenMapExtension_smul (schurMultiplierOperator M).toLinearMap
      (schurMultiplierNorm_def p M ▸ hM) c

end

/-- The extension of the multiplier with symbol `0` is zero. -/
@[simp]
theorem schurMultiplierExtension_zero :
    schurMultiplierExtension (p := p) (0 : Lp 𝕜 ∞ (μ.prod ν)) (by simp) = 0 := by
  simp [schurMultiplierExtension_def]

/-- The extension of the multiplier with constant symbol `1` is the identity of `S_p`. -/
@[simp]
theorem schurMultiplierExtension_one :
    schurMultiplierExtension (p := p) (1 : Lp 𝕜 ∞ (μ.prod ν)) schurMultiplierNorm_one_ne_top =
      1 := by
  simp only [schurMultiplierExtension_def, schurMultiplierOperator_one]
  exact LinearMap.schattenMapExtension_id

/-- The extension is additive in the symbol. -/
theorem schurMultiplierExtension_add {M N : Lp 𝕜 ∞ (μ.prod ν)}
    (hM : schurMultiplierNorm p M ≠ ∞) (hN : schurMultiplierNorm p N ≠ ∞) :
    schurMultiplierExtension (M + N) (schurMultiplierNorm_add_ne_top hM hN) =
      schurMultiplierExtension M hM + schurMultiplierExtension N hN := by
  simpa only [schurMultiplierExtension_def, schurMultiplierOperator_add,
    ContinuousLinearMap.toLinearMap_add] using
    LinearMap.schattenMapExtension_add (schurMultiplierNorm_def p M ▸ hM)
      (schurMultiplierNorm_def p N ▸ hN)

/-- **The extension is multiplicative in the symbol**: `S_{MN} = S_M S_N` on `S_p`. -/
theorem schurMultiplierExtension_mul {M N : Lp 𝕜 ∞ (μ.prod ν)}
    (hM : schurMultiplierNorm p M ≠ ∞) (hN : schurMultiplierNorm p N ≠ ∞) :
    schurMultiplierExtension (M * N) (schurMultiplierNorm_mul_ne_top hM hN) =
      (schurMultiplierExtension M hM).comp (schurMultiplierExtension N hN) := by
  simpa only [schurMultiplierExtension_def, schurMultiplierOperator_mul,
    ContinuousLinearMap.toLinearMap_comp] using
    LinearMap.schattenMapExtension_comp (schurMultiplierNorm_def p M ▸ hM)
      (schurMultiplierNorm_def p N ▸ hN)

/-- **Elementary symbols on `S_p`.** The Schur multiplier with symbol `(x, y) ↦ f x * g y` extends
to the two-sided multiplication `A ↦ D_f A D_g` on all of `S_p`. -/
@[simp]
theorem toContinuousLinearMap_schurMultiplierExtension_prodMul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (schurMultiplierExtension (prodMul f g) (schurMultiplierNorm_prodMul_ne_top f g)
      A).toContinuousLinearMap =
        multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g := by
  simp only [schurMultiplierExtension_def, toLinearMap_schurMultiplierOperator_prodMul]
  exact ContinuousLinearMap.toContinuousLinearMap_schattenMapExtension_compCompₗ _ _ A

end MeasureTheory.Lp
